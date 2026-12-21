theory test_prime_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "test_prime_lib"
begin

named_theorems test_prime_goal_vc_proofs "Primary VC proofs"

locale test_prime_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation test_prime_safety_wit_1 :: "bool" where
  "test_prime_safety_wit_1 \<equiv>
    (\<forall> (x::int).
      ((0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation test_prime_safety_wit_2 :: "bool" where
  "test_prime_safety_wit_2 \<equiv>
    (\<forall> (x::int).
      ((x < 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation test_prime_safety_wit_3 :: "bool" where
  "test_prime_safety_wit_3 \<equiv>
    (\<forall> (x::int).
      ((x >= 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |->_)
  ** (store_uint (cenv_variable_address qcp_selected_env ''x'') x)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation test_prime_safety_wit_4 :: "bool" where
  "test_prime_safety_wit_4 \<equiv>
    (\<forall> (x::int) (d::int).
      ((d < x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= x) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)) |-- (  \<lceil>(d ~= 0)\<rceil>\<^sub>p))))"

abbreviation test_prime_safety_wit_5 :: "bool" where
  "test_prime_safety_wit_5 \<equiv>
    (\<forall> (x::int) (d::int).
      ((d < x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= x) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation test_prime_safety_wit_6 :: "bool" where
  "test_prime_safety_wit_6 \<equiv>
    (\<forall> (x::int) (d::int).
      (((x % d) = 0) \<longrightarrow>
      (d < x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= x) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation test_prime_safety_wit_7 :: "bool" where
  "test_prime_safety_wit_7 \<equiv>
    (\<forall> (x::int) (d::int).
      (((x % d) ~= 0) \<longrightarrow>
      (d < x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= x) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)) |-- (  \<lceil>((d + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (d + 1))\<rceil>\<^sub>p))))"

abbreviation test_prime_safety_wit_8 :: "bool" where
  "test_prime_safety_wit_8 \<equiv>
    (\<forall> (x::int) (d::int).
      (((x % d) ~= 0) \<longrightarrow>
      (d < x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= x) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation test_prime_safety_wit_9 :: "bool" where
  "test_prime_safety_wit_9 \<equiv>
    (\<forall> (x::int) (d::int).
      ((d >= x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= x) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation test_prime_entail_wit_1 :: "bool" where
  "test_prime_entail_wit_1 \<equiv>
    (
(\<forall> (x::int).
      ((x >= 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((2::int) <= 2)\<rceil>\<^sub>p &&
  \<lceil>(2 <= x)\<rceil>\<^sub>p &&
  \<lceil>(2 <= x)\<rceil>\<^sub>p &&
  \<lceil>(x <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>~((HasFactorBetween x (2::int) (2::int)))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int).
      ((x >= 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>~((HasFactorBetween x (2::int) (2::int)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation test_prime_entail_wit_1_split_goal_1 :: "bool" where
  "test_prime_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (x::int).
      ((x >= 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) (2::int)))))"

abbreviation test_prime_entail_wit_2 :: "bool" where
  "test_prime_entail_wit_2 \<equiv>
    (
(\<forall> (x::int) (d::int).
      (((x % d) ~= 0) \<longrightarrow>
      (d < x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= x) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(2 <= (d + 1))\<rceil>\<^sub>p &&
  \<lceil>((d + 1) <= x)\<rceil>\<^sub>p &&
  \<lceil>(2 <= x)\<rceil>\<^sub>p &&
  \<lceil>(x <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>~((HasFactorBetween x (2::int) (d + 1)))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int) (d::int).
      (((x % d) ~= 0) \<longrightarrow>
      (d < x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= x) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>~((HasFactorBetween x (2::int) (d + 1)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation test_prime_entail_wit_2_split_goal_1 :: "bool" where
  "test_prime_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (x::int) (d::int).
      (((x % d) ~= 0) \<longrightarrow>
      (d < x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= x) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ~((HasFactorBetween x (2::int) (d + 1)))))"

abbreviation test_prime_return_wit_1 :: "bool" where
  "test_prime_return_wit_1 \<equiv>
    (
(\<forall> (x::int) (d::int).
      ((d >= x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= x) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((1::int) = 1)\<rceil>\<^sub>p &&
  \<lceil>(prime x)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int) (d::int).
      ((d >= x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= x) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(prime x)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation test_prime_return_wit_1_split_goal_1 :: "bool" where
  "test_prime_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (x::int) (d::int).
      ((d >= x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= x) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      (prime x)))"

abbreviation test_prime_return_wit_2 :: "bool" where
  "test_prime_return_wit_2 \<equiv>
    (
(\<forall> (x::int) (d::int).
      (((x % d) = 0) \<longrightarrow>
      (d < x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= x) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((0::int) = 0)\<rceil>\<^sub>p &&
  \<lceil>~((prime x))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int) (d::int).
      (((x % d) = 0) \<longrightarrow>
      (d < x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= x) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>~((prime x))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation test_prime_return_wit_2_split_goal_1 :: "bool" where
  "test_prime_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (x::int) (d::int).
      (((x % d) = 0) \<longrightarrow>
      (d < x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= x) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ~((prime x))))"

abbreviation test_prime_return_wit_3 :: "bool" where
  "test_prime_return_wit_3 \<equiv>
    (
(\<forall> (x::int).
      ((x < 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((0::int) = 0)\<rceil>\<^sub>p &&
  \<lceil>~((prime x))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int).
      ((x < 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>~((prime x))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation test_prime_return_wit_3_split_goal_1 :: "bool" where
  "test_prime_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (x::int).
      ((x < 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((prime x))))"

abbreviation test_prime_sqrt_safety_wit_1 :: "bool" where
  "test_prime_sqrt_safety_wit_1 \<equiv>
    (\<forall> (x::int).
      ((0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation test_prime_sqrt_safety_wit_2 :: "bool" where
  "test_prime_sqrt_safety_wit_2 \<equiv>
    (\<forall> (x::int).
      ((x < 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation test_prime_sqrt_safety_wit_3 :: "bool" where
  "test_prime_sqrt_safety_wit_3 \<equiv>
    (\<forall> (x::int).
      ((x >= 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |->_)
  ** (store_uint (cenv_variable_address qcp_selected_env ''x'') x)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation test_prime_sqrt_safety_wit_4 :: "bool" where
  "test_prime_sqrt_safety_wit_4 \<equiv>
    (\<forall> (x::int) (d::int).
      ((2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)) |-- (  \<lceil>((d * d) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (d * d))\<rceil>\<^sub>p))))"

abbreviation test_prime_sqrt_safety_wit_5 :: "bool" where
  "test_prime_sqrt_safety_wit_5 \<equiv>
    (\<forall> (x::int) (d::int).
      (((d * d) <= x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)) |-- (  \<lceil>(d ~= 0)\<rceil>\<^sub>p))))"

abbreviation test_prime_sqrt_safety_wit_6 :: "bool" where
  "test_prime_sqrt_safety_wit_6 \<equiv>
    (\<forall> (x::int) (d::int).
      (((d * d) <= x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation test_prime_sqrt_safety_wit_7 :: "bool" where
  "test_prime_sqrt_safety_wit_7 \<equiv>
    (\<forall> (x::int) (d::int).
      (((x % d) = 0) \<longrightarrow>
      ((d * d) <= x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation test_prime_sqrt_safety_wit_8 :: "bool" where
  "test_prime_sqrt_safety_wit_8 \<equiv>
    (\<forall> (x::int) (d::int).
      (((x % d) ~= 0) \<longrightarrow>
      ((d * d) <= x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)) |-- (  \<lceil>((d + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (d + 1))\<rceil>\<^sub>p))))"

abbreviation test_prime_sqrt_safety_wit_9 :: "bool" where
  "test_prime_sqrt_safety_wit_9 \<equiv>
    (\<forall> (x::int) (d::int).
      (((x % d) ~= 0) \<longrightarrow>
      ((d * d) <= x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation test_prime_sqrt_safety_wit_10 :: "bool" where
  "test_prime_sqrt_safety_wit_10 \<equiv>
    (\<forall> (x::int) (d::int).
      (((d * d) > x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  (store_uint (cenv_variable_address qcp_selected_env ''x'') x)
  ** ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation test_prime_sqrt_entail_wit_1 :: "bool" where
  "test_prime_sqrt_entail_wit_1 \<equiv>
    (
(\<forall> (x::int).
      ((x >= 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((2::int) <= 2)\<rceil>\<^sub>p &&
  \<lceil>((2::int) <= 31624)\<rceil>\<^sub>p &&
  \<lceil>(2 <= x)\<rceil>\<^sub>p &&
  \<lceil>(x <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>~((HasFactorBetween x (2::int) (2::int)))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int).
      ((x >= 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>~((HasFactorBetween x (2::int) (2::int)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation test_prime_sqrt_entail_wit_1_split_goal_1 :: "bool" where
  "test_prime_sqrt_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (x::int).
      ((x >= 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) (2::int)))))"

abbreviation test_prime_sqrt_entail_wit_2 :: "bool" where
  "test_prime_sqrt_entail_wit_2 \<equiv>
    (
(\<forall> (x::int) (d::int).
      (((x % d) ~= 0) \<longrightarrow>
      ((d * d) <= x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(2 <= (d + 1))\<rceil>\<^sub>p &&
  \<lceil>((d + 1) <= 31624)\<rceil>\<^sub>p &&
  \<lceil>(2 <= x)\<rceil>\<^sub>p &&
  \<lceil>(x <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>~((HasFactorBetween x (2::int) (d + 1)))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int) (d::int).
      (((x % d) ~= 0) \<longrightarrow>
      ((d * d) <= x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>~((HasFactorBetween x (2::int) (d + 1)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation test_prime_sqrt_entail_wit_2_split_goal_1 :: "bool" where
  "test_prime_sqrt_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (x::int) (d::int).
      (((x % d) ~= 0) \<longrightarrow>
      ((d * d) <= x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ~((HasFactorBetween x (2::int) (d + 1)))))"

abbreviation test_prime_sqrt_return_wit_1 :: "bool" where
  "test_prime_sqrt_return_wit_1 \<equiv>
    (
(\<forall> (x::int) (d::int).
      (((d * d) > x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((1::int) = 1)\<rceil>\<^sub>p &&
  \<lceil>(prime x)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int) (d::int).
      (((d * d) > x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(prime x)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation test_prime_sqrt_return_wit_1_split_goal_1 :: "bool" where
  "test_prime_sqrt_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (x::int) (d::int).
      (((d * d) > x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      (prime x)))"

abbreviation test_prime_sqrt_return_wit_2 :: "bool" where
  "test_prime_sqrt_return_wit_2 \<equiv>
    (
(\<forall> (x::int) (d::int).
      (((x % d) = 0) \<longrightarrow>
      ((d * d) <= x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((0::int) = 0)\<rceil>\<^sub>p &&
  \<lceil>~((prime x))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int) (d::int).
      (((x % d) = 0) \<longrightarrow>
      ((d * d) <= x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>~((prime x))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation test_prime_sqrt_return_wit_2_split_goal_1 :: "bool" where
  "test_prime_sqrt_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (x::int) (d::int).
      (((x % d) = 0) \<longrightarrow>
      ((d * d) <= x) \<longrightarrow>
      (2 <= d) \<longrightarrow>
      (d <= 31624) \<longrightarrow>
      (2 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((HasFactorBetween x (2::int) d)) \<longrightarrow>
      ~((prime x))))"

abbreviation test_prime_sqrt_return_wit_3 :: "bool" where
  "test_prime_sqrt_return_wit_3 \<equiv>
    (
(\<forall> (x::int).
      ((x < 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((0::int) = 0)\<rceil>\<^sub>p &&
  \<lceil>~((prime x))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int).
      ((x < 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>~((prime x))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation test_prime_sqrt_return_wit_3_split_goal_1 :: "bool" where
  "test_prime_sqrt_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (x::int).
      ((x < 2) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 1000000000) \<longrightarrow>
      ~((prime x))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["prime", "HasFactorBetween"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + test_prime_goal_Operations 
+
  assumes proof_of_test_prime_safety_wit_1: "test_prime_safety_wit_1"
  and proof_of_test_prime_safety_wit_2: "test_prime_safety_wit_2"
  and proof_of_test_prime_safety_wit_3: "test_prime_safety_wit_3"
  and proof_of_test_prime_safety_wit_4: "test_prime_safety_wit_4"
  and proof_of_test_prime_safety_wit_5: "test_prime_safety_wit_5"
  and proof_of_test_prime_safety_wit_6: "test_prime_safety_wit_6"
  and proof_of_test_prime_safety_wit_7: "test_prime_safety_wit_7"
  and proof_of_test_prime_safety_wit_8: "test_prime_safety_wit_8"
  and proof_of_test_prime_safety_wit_9: "test_prime_safety_wit_9"
  and proof_of_test_prime_entail_wit_1: "test_prime_entail_wit_1"
  and proof_of_test_prime_entail_wit_2: "test_prime_entail_wit_2"
  and proof_of_test_prime_return_wit_1: "test_prime_return_wit_1"
  and proof_of_test_prime_return_wit_2: "test_prime_return_wit_2"
  and proof_of_test_prime_return_wit_3: "test_prime_return_wit_3"
  and proof_of_test_prime_sqrt_safety_wit_1: "test_prime_sqrt_safety_wit_1"
  and proof_of_test_prime_sqrt_safety_wit_2: "test_prime_sqrt_safety_wit_2"
  and proof_of_test_prime_sqrt_safety_wit_3: "test_prime_sqrt_safety_wit_3"
  and proof_of_test_prime_sqrt_safety_wit_4: "test_prime_sqrt_safety_wit_4"
  and proof_of_test_prime_sqrt_safety_wit_5: "test_prime_sqrt_safety_wit_5"
  and proof_of_test_prime_sqrt_safety_wit_6: "test_prime_sqrt_safety_wit_6"
  and proof_of_test_prime_sqrt_safety_wit_7: "test_prime_sqrt_safety_wit_7"
  and proof_of_test_prime_sqrt_safety_wit_8: "test_prime_sqrt_safety_wit_8"
  and proof_of_test_prime_sqrt_safety_wit_9: "test_prime_sqrt_safety_wit_9"
  and proof_of_test_prime_sqrt_safety_wit_10: "test_prime_sqrt_safety_wit_10"
  and proof_of_test_prime_sqrt_entail_wit_1: "test_prime_sqrt_entail_wit_1"
  and proof_of_test_prime_sqrt_entail_wit_2: "test_prime_sqrt_entail_wit_2"
  and proof_of_test_prime_sqrt_return_wit_1: "test_prime_sqrt_return_wit_1"
  and proof_of_test_prime_sqrt_return_wit_2: "test_prime_sqrt_return_wit_2"
  and proof_of_test_prime_sqrt_return_wit_3: "test_prime_sqrt_return_wit_3"

end
