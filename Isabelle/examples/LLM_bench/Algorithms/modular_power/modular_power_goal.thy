theory modular_power_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "modular_power_lib"
begin

named_theorems modular_power_goal_vc_proofs "Primary VC proofs"

locale modular_power_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation modular_power_safety_wit_1 :: "bool" where
  "modular_power_safety_wit_1 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int).
      ((0 <= a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''result'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation modular_power_safety_wit_2 :: "bool" where
  "modular_power_safety_wit_2 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      ((2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''result'') # INT |-> result)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation modular_power_safety_wit_3 :: "bool" where
  "modular_power_safety_wit_3 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      ((b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''result'') # INT |-> result)) |-- (  \<lceil>((b_2 ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_power_safety_wit_4 :: "bool" where
  "modular_power_safety_wit_4 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      ((b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''result'') # INT |-> result)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation modular_power_safety_wit_5 :: "bool" where
  "modular_power_safety_wit_5 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      ((b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''result'') # INT |-> result)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation modular_power_safety_wit_6 :: "bool" where
  "modular_power_safety_wit_6 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''result'') # INT |-> result)) |-- (  \<lceil>(((result * a_2) ~= (-9223372036854775808)) | (modulus ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(modulus ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_power_safety_wit_7 :: "bool" where
  "modular_power_safety_wit_7 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''result'') # INT |-> result)) |-- (  \<lceil>((result * a_2) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (result * a_2))\<rceil>\<^sub>p))))"

abbreviation modular_power_safety_wit_8 :: "bool" where
  "modular_power_safety_wit_8 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''result'') # INT |-> (signed_last_nbits ((result * a_2) % modulus) (32::int) :: int))) |-- (  \<lceil>(((a_2 * a_2) ~= (-9223372036854775808)) | (modulus ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(modulus ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_power_safety_wit_9 :: "bool" where
  "modular_power_safety_wit_9 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''result'') # INT |-> (signed_last_nbits ((result * a_2) % modulus) (32::int) :: int))) |-- (  \<lceil>((a_2 * a_2) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (a_2 * a_2))\<rceil>\<^sub>p))))"

abbreviation modular_power_safety_wit_10 :: "bool" where
  "modular_power_safety_wit_10 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''result'') # INT |-> result)) |-- (  \<lceil>(((a_2 * a_2) ~= (-9223372036854775808)) | (modulus ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(modulus ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_power_safety_wit_11 :: "bool" where
  "modular_power_safety_wit_11 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''result'') # INT |-> result)) |-- (  \<lceil>((a_2 * a_2) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (a_2 * a_2))\<rceil>\<^sub>p))))"

abbreviation modular_power_safety_wit_12 :: "bool" where
  "modular_power_safety_wit_12 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''result'') # INT |-> (signed_last_nbits ((result * a_2) % modulus) (32::int) :: int))) |-- (  \<lceil>((b_2 ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_power_safety_wit_13 :: "bool" where
  "modular_power_safety_wit_13 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''result'') # INT |-> (signed_last_nbits ((result * a_2) % modulus) (32::int) :: int))) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation modular_power_safety_wit_14 :: "bool" where
  "modular_power_safety_wit_14 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''result'') # INT |-> result)) |-- (  \<lceil>((b_2 ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_power_safety_wit_15 :: "bool" where
  "modular_power_safety_wit_15 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int))
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''result'') # INT |-> result)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation modular_power_entail_wit_1 :: "bool" where
  "modular_power_entail_wit_1 \<equiv>
    (
(\<forall> (a::int) (b::int) (modulus::int).
      ((0 <= a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(2 <= modulus)\<rceil>\<^sub>p &&
  \<lceil>(modulus <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= a)\<rceil>\<^sub>p &&
  \<lceil>(a < modulus)\<rceil>\<^sub>p &&
  \<lceil>(0 <= b)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 < modulus)\<rceil>\<^sub>p &&
  \<lceil>(ModularPowerProgress a b modulus a b (1::int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (modulus::int).
      ((0 <= a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularPowerProgress a b modulus a b (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation modular_power_entail_wit_1_split_goal_1 :: "bool" where
  "modular_power_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int).
      ((0 <= a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (0 <= b) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (ModularPowerProgress a b modulus a b (1::int))))"

abbreviation modular_power_entail_wit_2_1 :: "bool" where
  "modular_power_entail_wit_2_1 \<equiv>
    (
(\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(2 <= modulus)\<rceil>\<^sub>p &&
  \<lceil>(modulus <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>((signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int) < modulus)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (b_2 \<div> 2))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (signed_last_nbits ((result * a_2) % modulus) (32::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>((signed_last_nbits ((result * a_2) % modulus) (32::int) :: int) < modulus)\<rceil>\<^sub>p &&
  \<lceil>(ModularPowerProgress a b modulus (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int) (b_2 \<div> 2) (signed_last_nbits ((result * a_2) % modulus) (32::int) :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularPowerProgress a b modulus (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int) (b_2 \<div> 2) (signed_last_nbits ((result * a_2) % modulus) (32::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>((signed_last_nbits ((result * a_2) % modulus) (32::int) :: int) < modulus)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (signed_last_nbits ((result * a_2) % modulus) (32::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (b_2 \<div> 2))\<rceil>\<^sub>p &&
  \<lceil>((signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int) < modulus)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation modular_power_entail_wit_2_1_split_goal_1 :: "bool" where
  "modular_power_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      (ModularPowerProgress a b modulus (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int) (b_2 \<div> 2) (signed_last_nbits ((result * a_2) % modulus) (32::int) :: int))))"

abbreviation modular_power_entail_wit_2_1_split_goal_2 :: "bool" where
  "modular_power_entail_wit_2_1_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((signed_last_nbits ((result * a_2) % modulus) (32::int) :: int) < modulus)))"

abbreviation modular_power_entail_wit_2_1_split_goal_3 :: "bool" where
  "modular_power_entail_wit_2_1_split_goal_3 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      (0 <= (signed_last_nbits ((result * a_2) % modulus) (32::int) :: int))))"

abbreviation modular_power_entail_wit_2_1_split_goal_4 :: "bool" where
  "modular_power_entail_wit_2_1_split_goal_4 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      (0 <= (b_2 \<div> 2))))"

abbreviation modular_power_entail_wit_2_1_split_goal_5 :: "bool" where
  "modular_power_entail_wit_2_1_split_goal_5 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int) < modulus)))"

abbreviation modular_power_entail_wit_2_1_split_goal_6 :: "bool" where
  "modular_power_entail_wit_2_1_split_goal_6 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      (0 <= (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int))))"

abbreviation modular_power_entail_wit_2_2 :: "bool" where
  "modular_power_entail_wit_2_2 \<equiv>
    (
(\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(2 <= modulus)\<rceil>\<^sub>p &&
  \<lceil>(modulus <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>((signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int) < modulus)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (b_2 \<div> 2))\<rceil>\<^sub>p &&
  \<lceil>(0 <= result)\<rceil>\<^sub>p &&
  \<lceil>(result < modulus)\<rceil>\<^sub>p &&
  \<lceil>(ModularPowerProgress a b modulus (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int) (b_2 \<div> 2) result)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularPowerProgress a b modulus (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int) (b_2 \<div> 2) result)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (b_2 \<div> 2))\<rceil>\<^sub>p &&
  \<lceil>((signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int) < modulus)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation modular_power_entail_wit_2_2_split_goal_1 :: "bool" where
  "modular_power_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      (ModularPowerProgress a b modulus (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int) (b_2 \<div> 2) result)))"

abbreviation modular_power_entail_wit_2_2_split_goal_2 :: "bool" where
  "modular_power_entail_wit_2_2_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      (0 <= (b_2 \<div> 2))))"

abbreviation modular_power_entail_wit_2_2_split_goal_3 :: "bool" where
  "modular_power_entail_wit_2_2_split_goal_3 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int) < modulus)))"

abbreviation modular_power_entail_wit_2_2_split_goal_4 :: "bool" where
  "modular_power_entail_wit_2_2_split_goal_4 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      (0 <= (signed_last_nbits ((a_2 * a_2) % modulus) (32::int) :: int))))"

abbreviation modular_power_return_wit_1 :: "bool" where
  "modular_power_return_wit_1 \<equiv>
    (
(\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      ((b_2 <= 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularPower a b modulus result)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      ((b_2 <= 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularPower a b modulus result)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation modular_power_return_wit_1_split_goal_1 :: "bool" where
  "modular_power_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (a_2::int) (b_2::int) (result::int).
      ((b_2 <= 0) \<longrightarrow>
      (2 <= modulus) \<longrightarrow>
      (modulus <= 100000) \<longrightarrow>
      (0 <= a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (0 <= result) \<longrightarrow>
      (result < modulus) \<longrightarrow>
      (ModularPowerProgress a b modulus a_2 b_2 result) \<longrightarrow>
      (ModularPower a b modulus result)))"

ML_val \<open>Printer_External_Syntax.check @{context} ["ModularPower", "signed_last_nbits", "ModularPowerProgress"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + modular_power_goal_Operations 
+
  assumes proof_of_modular_power_safety_wit_1: "modular_power_safety_wit_1"
  and proof_of_modular_power_safety_wit_2: "modular_power_safety_wit_2"
  and proof_of_modular_power_safety_wit_3: "modular_power_safety_wit_3"
  and proof_of_modular_power_safety_wit_4: "modular_power_safety_wit_4"
  and proof_of_modular_power_safety_wit_5: "modular_power_safety_wit_5"
  and proof_of_modular_power_safety_wit_6: "modular_power_safety_wit_6"
  and proof_of_modular_power_safety_wit_7: "modular_power_safety_wit_7"
  and proof_of_modular_power_safety_wit_8: "modular_power_safety_wit_8"
  and proof_of_modular_power_safety_wit_9: "modular_power_safety_wit_9"
  and proof_of_modular_power_safety_wit_10: "modular_power_safety_wit_10"
  and proof_of_modular_power_safety_wit_11: "modular_power_safety_wit_11"
  and proof_of_modular_power_safety_wit_12: "modular_power_safety_wit_12"
  and proof_of_modular_power_safety_wit_13: "modular_power_safety_wit_13"
  and proof_of_modular_power_safety_wit_14: "modular_power_safety_wit_14"
  and proof_of_modular_power_safety_wit_15: "modular_power_safety_wit_15"
  and proof_of_modular_power_entail_wit_1: "modular_power_entail_wit_1"
  and proof_of_modular_power_entail_wit_2_1: "modular_power_entail_wit_2_1"
  and proof_of_modular_power_entail_wit_2_2: "modular_power_entail_wit_2_2"
  and proof_of_modular_power_return_wit_1: "modular_power_return_wit_1"

end
