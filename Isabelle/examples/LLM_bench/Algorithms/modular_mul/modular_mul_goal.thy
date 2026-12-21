theory modular_mul_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "modular_mul_lib"
begin

named_theorems modular_mul_goal_vc_proofs "Primary VC proofs"

locale modular_mul_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation modular_mul_safety_wit_1 :: "bool" where
  "modular_mul_safety_wit_1 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int).
      (((0 - modulus) < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''res'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_2 :: "bool" where
  "modular_mul_safety_wit_2 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int).
      (((0 - modulus) < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''flag'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_3 :: "bool" where
  "modular_mul_safety_wit_3 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int).
      (((0 - modulus) < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_4 :: "bool" where
  "modular_mul_safety_wit_4 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int).
      ((b < 0) \<longrightarrow>
      ((0 - modulus) < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)) |-- (  \<lceil>(b ~= (INT_MIN))\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_5 :: "bool" where
  "modular_mul_safety_wit_5 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int).
      ((b < 0) \<longrightarrow>
      ((0 - modulus) < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> (-b))
  ** ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)) |-- (  \<lceil>((1::int) ~= (INT_MIN))\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_6 :: "bool" where
  "modular_mul_safety_wit_6 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int).
      ((b < 0) \<longrightarrow>
      ((0 - modulus) < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> (-b))
  ** ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_7 :: "bool" where
  "modular_mul_safety_wit_7 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_8 :: "bool" where
  "modular_mul_safety_wit_8 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_9 :: "bool" where
  "modular_mul_safety_wit_9 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>((b_2 ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_10 :: "bool" where
  "modular_mul_safety_wit_10 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>((b_2 ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_11 :: "bool" where
  "modular_mul_safety_wit_11 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_12 :: "bool" where
  "modular_mul_safety_wit_12 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_13 :: "bool" where
  "modular_mul_safety_wit_13 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_14 :: "bool" where
  "modular_mul_safety_wit_14 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_15 :: "bool" where
  "modular_mul_safety_wit_15 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>(((res + a_2) ~= (INT_MIN)) | (modulus ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(modulus ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_16 :: "bool" where
  "modular_mul_safety_wit_16 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>((res + a_2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (res + a_2))\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_17 :: "bool" where
  "modular_mul_safety_wit_17 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>(((res + a_2) ~= (INT_MIN)) | (modulus ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(modulus ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_18 :: "bool" where
  "modular_mul_safety_wit_18 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>((res + a_2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (res + a_2))\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_19 :: "bool" where
  "modular_mul_safety_wit_19 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> ((res + a_2) % modulus))) |-- (  \<lceil>((b_2 ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_20 :: "bool" where
  "modular_mul_safety_wit_20 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> ((res + a_2) % modulus))) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_21 :: "bool" where
  "modular_mul_safety_wit_21 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> ((res + a_2) % modulus))) |-- (  \<lceil>((b_2 ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_22 :: "bool" where
  "modular_mul_safety_wit_22 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> ((res + a_2) % modulus))) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_23 :: "bool" where
  "modular_mul_safety_wit_23 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>((b_2 ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_24 :: "bool" where
  "modular_mul_safety_wit_24 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_25 :: "bool" where
  "modular_mul_safety_wit_25 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>((b_2 ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_26 :: "bool" where
  "modular_mul_safety_wit_26 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_27 :: "bool" where
  "modular_mul_safety_wit_27 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> (b_2 \<div> 2))
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> ((res + a_2) % modulus))) |-- (  \<lceil>(((a_2 + a_2) ~= (INT_MIN)) | (modulus ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(modulus ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_28 :: "bool" where
  "modular_mul_safety_wit_28 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> (b_2 \<div> 2))
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> ((res + a_2) % modulus))) |-- (  \<lceil>((a_2 + a_2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (a_2 + a_2))\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_29 :: "bool" where
  "modular_mul_safety_wit_29 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> (b_2 \<div> 2))
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> ((res + a_2) % modulus))) |-- (  \<lceil>(((a_2 + a_2) ~= (INT_MIN)) | (modulus ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(modulus ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_30 :: "bool" where
  "modular_mul_safety_wit_30 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> (b_2 \<div> 2))
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> ((res + a_2) % modulus))) |-- (  \<lceil>((a_2 + a_2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (a_2 + a_2))\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_31 :: "bool" where
  "modular_mul_safety_wit_31 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> (b_2 \<div> 2))
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>(((a_2 + a_2) ~= (INT_MIN)) | (modulus ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(modulus ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_32 :: "bool" where
  "modular_mul_safety_wit_32 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> (b_2 \<div> 2))
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>((a_2 + a_2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (a_2 + a_2))\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_33 :: "bool" where
  "modular_mul_safety_wit_33 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> (b_2 \<div> 2))
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>(((a_2 + a_2) ~= (INT_MIN)) | (modulus ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(modulus ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_34 :: "bool" where
  "modular_mul_safety_wit_34 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> (b_2 \<div> 2))
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>((a_2 + a_2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (a_2 + a_2))\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_35 :: "bool" where
  "modular_mul_safety_wit_35 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((b_2 <= 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>((res * flag) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (res * flag))\<rceil>\<^sub>p))))"

abbreviation modular_mul_safety_wit_36 :: "bool" where
  "modular_mul_safety_wit_36 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((b_2 <= 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b_2)
  ** ((cenv_variable_address qcp_selected_env ''flag'') # INT |-> flag)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a_2)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)) |-- (  \<lceil>((res * flag) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (res * flag))\<rceil>\<^sub>p))))"

abbreviation modular_mul_entail_wit_1_1 :: "bool" where
  "modular_mul_entail_wit_1_1 \<equiv>
    (
(\<forall> (a::int) (b::int) (modulus::int).
      ((b < 0) \<longrightarrow>
      ((0 - modulus) < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 < modulus)\<rceil>\<^sub>p &&
  \<lceil>((modulus * 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (-b))\<rceil>\<^sub>p &&
  \<lceil>((-b) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((-(1::int)) = (0 - 1))\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < a)\<rceil>\<^sub>p &&
  \<lceil>(a < modulus)\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < 0)\<rceil>\<^sub>p &&
  \<lceil>(0 < modulus)\<rceil>\<^sub>p &&
  \<lceil>(ModularMulProgress a b modulus a (-b) (0::int) (-(1::int)))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (modulus::int).
      ((b < 0) \<longrightarrow>
      ((0 - modulus) < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularMulProgress a b modulus a (-b) (0::int) (-(1::int)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation modular_mul_entail_wit_1_1_split_goal_1 :: "bool" where
  "modular_mul_entail_wit_1_1_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int).
      ((b < 0) \<longrightarrow>
      ((0 - modulus) < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (ModularMulProgress a b modulus a (-b) (0::int) (-(1::int)))))"

abbreviation modular_mul_entail_wit_1_2 :: "bool" where
  "modular_mul_entail_wit_1_2 \<equiv>
    (
(\<forall> (a::int) (b::int) (modulus::int).
      ((b >= 0) \<longrightarrow>
      ((0 - modulus) < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 < modulus)\<rceil>\<^sub>p &&
  \<lceil>((modulus * 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= b)\<rceil>\<^sub>p &&
  \<lceil>(b <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((1::int) = 1)\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < a)\<rceil>\<^sub>p &&
  \<lceil>(a < modulus)\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < 0)\<rceil>\<^sub>p &&
  \<lceil>(0 < modulus)\<rceil>\<^sub>p &&
  \<lceil>(ModularMulProgress a b modulus a b (0::int) (1::int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (modulus::int).
      ((b >= 0) \<longrightarrow>
      ((0 - modulus) < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularMulProgress a b modulus a b (0::int) (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation modular_mul_entail_wit_1_2_split_goal_1 :: "bool" where
  "modular_mul_entail_wit_1_2_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int).
      ((b >= 0) \<longrightarrow>
      ((0 - modulus) < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (ModularMulProgress a b modulus a b (0::int) (1::int))))"

abbreviation modular_mul_entail_wit_2_1 :: "bool" where
  "modular_mul_entail_wit_2_1 \<equiv>
    (
(\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 < modulus)\<rceil>\<^sub>p &&
  \<lceil>((modulus * 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (b_2 \<div> 2))\<rceil>\<^sub>p &&
  \<lceil>((b_2 \<div> 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(flag = (0 - 1))\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < ((a_2 + a_2) % modulus))\<rceil>\<^sub>p &&
  \<lceil>(((a_2 + a_2) % modulus) < modulus)\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < ((res + a_2) % modulus))\<rceil>\<^sub>p &&
  \<lceil>(((res + a_2) % modulus) < modulus)\<rceil>\<^sub>p &&
  \<lceil>(ModularMulProgress a b modulus ((a_2 + a_2) % modulus) (b_2 \<div> 2) ((res + a_2) % modulus) flag)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularMulProgress a b modulus ((a_2 + a_2) % modulus) (b_2 \<div> 2) ((res + a_2) % modulus) ((0::int) - 1))\<rceil>\<^sub>p &&
  \<lceil>(((res + a_2) % modulus) < modulus)\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < ((res + a_2) % modulus))\<rceil>\<^sub>p &&
  \<lceil>(((a_2 + a_2) % modulus) < modulus)\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < ((a_2 + a_2) % modulus))\<rceil>\<^sub>p &&
  \<lceil>((b_2 \<div> 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (b_2 \<div> 2))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation modular_mul_entail_wit_2_1_split_goal_1 :: "bool" where
  "modular_mul_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (ModularMulProgress a b modulus ((a_2 + a_2) % modulus) (b_2 \<div> 2) ((res + a_2) % modulus) ((0::int) - 1))))"

abbreviation modular_mul_entail_wit_2_1_split_goal_2 :: "bool" where
  "modular_mul_entail_wit_2_1_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (((res + a_2) % modulus) < modulus)))"

abbreviation modular_mul_entail_wit_2_1_split_goal_3 :: "bool" where
  "modular_mul_entail_wit_2_1_split_goal_3 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((0 - modulus) < ((res + a_2) % modulus))))"

abbreviation modular_mul_entail_wit_2_1_split_goal_4 :: "bool" where
  "modular_mul_entail_wit_2_1_split_goal_4 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (((a_2 + a_2) % modulus) < modulus)))"

abbreviation modular_mul_entail_wit_2_1_split_goal_5 :: "bool" where
  "modular_mul_entail_wit_2_1_split_goal_5 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((0 - modulus) < ((a_2 + a_2) % modulus))))"

abbreviation modular_mul_entail_wit_2_1_split_goal_6 :: "bool" where
  "modular_mul_entail_wit_2_1_split_goal_6 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((b_2 \<div> 2) <= INT_MAX)))"

abbreviation modular_mul_entail_wit_2_1_split_goal_7 :: "bool" where
  "modular_mul_entail_wit_2_1_split_goal_7 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (0 <= (b_2 \<div> 2))))"

abbreviation modular_mul_entail_wit_2_2 :: "bool" where
  "modular_mul_entail_wit_2_2 \<equiv>
    (
(\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 < modulus)\<rceil>\<^sub>p &&
  \<lceil>((modulus * 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (b_2 \<div> 2))\<rceil>\<^sub>p &&
  \<lceil>((b_2 \<div> 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(flag = 1)\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < ((a_2 + a_2) % modulus))\<rceil>\<^sub>p &&
  \<lceil>(((a_2 + a_2) % modulus) < modulus)\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < ((res + a_2) % modulus))\<rceil>\<^sub>p &&
  \<lceil>(((res + a_2) % modulus) < modulus)\<rceil>\<^sub>p &&
  \<lceil>(ModularMulProgress a b modulus ((a_2 + a_2) % modulus) (b_2 \<div> 2) ((res + a_2) % modulus) flag)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularMulProgress a b modulus ((a_2 + a_2) % modulus) (b_2 \<div> 2) ((res + a_2) % modulus) (1::int))\<rceil>\<^sub>p &&
  \<lceil>(((res + a_2) % modulus) < modulus)\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < ((res + a_2) % modulus))\<rceil>\<^sub>p &&
  \<lceil>(((a_2 + a_2) % modulus) < modulus)\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < ((a_2 + a_2) % modulus))\<rceil>\<^sub>p &&
  \<lceil>((b_2 \<div> 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (b_2 \<div> 2))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation modular_mul_entail_wit_2_2_split_goal_1 :: "bool" where
  "modular_mul_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (ModularMulProgress a b modulus ((a_2 + a_2) % modulus) (b_2 \<div> 2) ((res + a_2) % modulus) (1::int))))"

abbreviation modular_mul_entail_wit_2_2_split_goal_2 :: "bool" where
  "modular_mul_entail_wit_2_2_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (((res + a_2) % modulus) < modulus)))"

abbreviation modular_mul_entail_wit_2_2_split_goal_3 :: "bool" where
  "modular_mul_entail_wit_2_2_split_goal_3 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((0 - modulus) < ((res + a_2) % modulus))))"

abbreviation modular_mul_entail_wit_2_2_split_goal_4 :: "bool" where
  "modular_mul_entail_wit_2_2_split_goal_4 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (((a_2 + a_2) % modulus) < modulus)))"

abbreviation modular_mul_entail_wit_2_2_split_goal_5 :: "bool" where
  "modular_mul_entail_wit_2_2_split_goal_5 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((0 - modulus) < ((a_2 + a_2) % modulus))))"

abbreviation modular_mul_entail_wit_2_2_split_goal_6 :: "bool" where
  "modular_mul_entail_wit_2_2_split_goal_6 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((b_2 \<div> 2) <= INT_MAX)))"

abbreviation modular_mul_entail_wit_2_2_split_goal_7 :: "bool" where
  "modular_mul_entail_wit_2_2_split_goal_7 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) = 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (0 <= (b_2 \<div> 2))))"

abbreviation modular_mul_entail_wit_2_3 :: "bool" where
  "modular_mul_entail_wit_2_3 \<equiv>
    (
(\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 < modulus)\<rceil>\<^sub>p &&
  \<lceil>((modulus * 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (b_2 \<div> 2))\<rceil>\<^sub>p &&
  \<lceil>((b_2 \<div> 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(flag = (0 - 1))\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < ((a_2 + a_2) % modulus))\<rceil>\<^sub>p &&
  \<lceil>(((a_2 + a_2) % modulus) < modulus)\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < res)\<rceil>\<^sub>p &&
  \<lceil>(res < modulus)\<rceil>\<^sub>p &&
  \<lceil>(ModularMulProgress a b modulus ((a_2 + a_2) % modulus) (b_2 \<div> 2) res flag)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularMulProgress a b modulus ((a_2 + a_2) % modulus) (b_2 \<div> 2) res ((0::int) - 1))\<rceil>\<^sub>p &&
  \<lceil>(((a_2 + a_2) % modulus) < modulus)\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < ((a_2 + a_2) % modulus))\<rceil>\<^sub>p &&
  \<lceil>((b_2 \<div> 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (b_2 \<div> 2))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation modular_mul_entail_wit_2_3_split_goal_1 :: "bool" where
  "modular_mul_entail_wit_2_3_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (ModularMulProgress a b modulus ((a_2 + a_2) % modulus) (b_2 \<div> 2) res ((0::int) - 1))))"

abbreviation modular_mul_entail_wit_2_3_split_goal_2 :: "bool" where
  "modular_mul_entail_wit_2_3_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (((a_2 + a_2) % modulus) < modulus)))"

abbreviation modular_mul_entail_wit_2_3_split_goal_3 :: "bool" where
  "modular_mul_entail_wit_2_3_split_goal_3 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((0 - modulus) < ((a_2 + a_2) % modulus))))"

abbreviation modular_mul_entail_wit_2_3_split_goal_4 :: "bool" where
  "modular_mul_entail_wit_2_3_split_goal_4 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((b_2 \<div> 2) <= INT_MAX)))"

abbreviation modular_mul_entail_wit_2_3_split_goal_5 :: "bool" where
  "modular_mul_entail_wit_2_3_split_goal_5 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (0 <= (b_2 \<div> 2))))"

abbreviation modular_mul_entail_wit_2_4 :: "bool" where
  "modular_mul_entail_wit_2_4 \<equiv>
    (
(\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 < modulus)\<rceil>\<^sub>p &&
  \<lceil>((modulus * 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (b_2 \<div> 2))\<rceil>\<^sub>p &&
  \<lceil>((b_2 \<div> 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(flag = 1)\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < ((a_2 + a_2) % modulus))\<rceil>\<^sub>p &&
  \<lceil>(((a_2 + a_2) % modulus) < modulus)\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < res)\<rceil>\<^sub>p &&
  \<lceil>(res < modulus)\<rceil>\<^sub>p &&
  \<lceil>(ModularMulProgress a b modulus ((a_2 + a_2) % modulus) (b_2 \<div> 2) res flag)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularMulProgress a b modulus ((a_2 + a_2) % modulus) (b_2 \<div> 2) res (1::int))\<rceil>\<^sub>p &&
  \<lceil>(((a_2 + a_2) % modulus) < modulus)\<rceil>\<^sub>p &&
  \<lceil>((0 - modulus) < ((a_2 + a_2) % modulus))\<rceil>\<^sub>p &&
  \<lceil>((b_2 \<div> 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (b_2 \<div> 2))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation modular_mul_entail_wit_2_4_split_goal_1 :: "bool" where
  "modular_mul_entail_wit_2_4_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (ModularMulProgress a b modulus ((a_2 + a_2) % modulus) (b_2 \<div> 2) res (1::int))))"

abbreviation modular_mul_entail_wit_2_4_split_goal_2 :: "bool" where
  "modular_mul_entail_wit_2_4_split_goal_2 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (((a_2 + a_2) % modulus) < modulus)))"

abbreviation modular_mul_entail_wit_2_4_split_goal_3 :: "bool" where
  "modular_mul_entail_wit_2_4_split_goal_3 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((0 - modulus) < ((a_2 + a_2) % modulus))))"

abbreviation modular_mul_entail_wit_2_4_split_goal_4 :: "bool" where
  "modular_mul_entail_wit_2_4_split_goal_4 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((b_2 \<div> 2) <= INT_MAX)))"

abbreviation modular_mul_entail_wit_2_4_split_goal_5 :: "bool" where
  "modular_mul_entail_wit_2_4_split_goal_5 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      (((b_2 % 2) ~= 1) \<longrightarrow>
      (b_2 > 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (0 <= (b_2 \<div> 2))))"

abbreviation modular_mul_return_wit_1 :: "bool" where
  "modular_mul_return_wit_1 \<equiv>
    (
(\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((b_2 <= 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularMul a b modulus (res * flag))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((b_2 <= 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularMul a b modulus (res * (0 - 1)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation modular_mul_return_wit_1_split_goal_1 :: "bool" where
  "modular_mul_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((b_2 <= 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = (0 - 1)) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (ModularMul a b modulus (res * (0 - 1)))))"

abbreviation modular_mul_return_wit_2 :: "bool" where
  "modular_mul_return_wit_2 \<equiv>
    (
(\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((b_2 <= 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularMul a b modulus (res * flag))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((b_2 <= 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularMul a b modulus (res * 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation modular_mul_return_wit_2_split_goal_1 :: "bool" where
  "modular_mul_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (modulus::int) (b_2::int) (flag::int) (a_2::int) (res::int).
      ((b_2 <= 0) \<longrightarrow>
      (0 < modulus) \<longrightarrow>
      ((modulus * 2) <= INT_MAX) \<longrightarrow>
      (0 <= b_2) \<longrightarrow>
      (b_2 <= INT_MAX) \<longrightarrow>
      (flag = 1) \<longrightarrow>
      ((0 - modulus) < a_2) \<longrightarrow>
      (a_2 < modulus) \<longrightarrow>
      ((0 - modulus) < res) \<longrightarrow>
      (res < modulus) \<longrightarrow>
      (ModularMulProgress a b modulus a_2 b_2 res flag) \<longrightarrow>
      (ModularMul a b modulus (res * 1))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["ModularMul", "ModularMulProgress", "INT_MAX", "INT_MIN"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + modular_mul_goal_Operations 
+
  assumes proof_of_modular_mul_safety_wit_1: "modular_mul_safety_wit_1"
  and proof_of_modular_mul_safety_wit_2: "modular_mul_safety_wit_2"
  and proof_of_modular_mul_safety_wit_3: "modular_mul_safety_wit_3"
  and proof_of_modular_mul_safety_wit_4: "modular_mul_safety_wit_4"
  and proof_of_modular_mul_safety_wit_5: "modular_mul_safety_wit_5"
  and proof_of_modular_mul_safety_wit_6: "modular_mul_safety_wit_6"
  and proof_of_modular_mul_safety_wit_7: "modular_mul_safety_wit_7"
  and proof_of_modular_mul_safety_wit_8: "modular_mul_safety_wit_8"
  and proof_of_modular_mul_safety_wit_9: "modular_mul_safety_wit_9"
  and proof_of_modular_mul_safety_wit_10: "modular_mul_safety_wit_10"
  and proof_of_modular_mul_safety_wit_11: "modular_mul_safety_wit_11"
  and proof_of_modular_mul_safety_wit_12: "modular_mul_safety_wit_12"
  and proof_of_modular_mul_safety_wit_13: "modular_mul_safety_wit_13"
  and proof_of_modular_mul_safety_wit_14: "modular_mul_safety_wit_14"
  and proof_of_modular_mul_safety_wit_15: "modular_mul_safety_wit_15"
  and proof_of_modular_mul_safety_wit_16: "modular_mul_safety_wit_16"
  and proof_of_modular_mul_safety_wit_17: "modular_mul_safety_wit_17"
  and proof_of_modular_mul_safety_wit_18: "modular_mul_safety_wit_18"
  and proof_of_modular_mul_safety_wit_19: "modular_mul_safety_wit_19"
  and proof_of_modular_mul_safety_wit_20: "modular_mul_safety_wit_20"
  and proof_of_modular_mul_safety_wit_21: "modular_mul_safety_wit_21"
  and proof_of_modular_mul_safety_wit_22: "modular_mul_safety_wit_22"
  and proof_of_modular_mul_safety_wit_23: "modular_mul_safety_wit_23"
  and proof_of_modular_mul_safety_wit_24: "modular_mul_safety_wit_24"
  and proof_of_modular_mul_safety_wit_25: "modular_mul_safety_wit_25"
  and proof_of_modular_mul_safety_wit_26: "modular_mul_safety_wit_26"
  and proof_of_modular_mul_safety_wit_27: "modular_mul_safety_wit_27"
  and proof_of_modular_mul_safety_wit_28: "modular_mul_safety_wit_28"
  and proof_of_modular_mul_safety_wit_29: "modular_mul_safety_wit_29"
  and proof_of_modular_mul_safety_wit_30: "modular_mul_safety_wit_30"
  and proof_of_modular_mul_safety_wit_31: "modular_mul_safety_wit_31"
  and proof_of_modular_mul_safety_wit_32: "modular_mul_safety_wit_32"
  and proof_of_modular_mul_safety_wit_33: "modular_mul_safety_wit_33"
  and proof_of_modular_mul_safety_wit_34: "modular_mul_safety_wit_34"
  and proof_of_modular_mul_safety_wit_35: "modular_mul_safety_wit_35"
  and proof_of_modular_mul_safety_wit_36: "modular_mul_safety_wit_36"
  and proof_of_modular_mul_entail_wit_1_1: "modular_mul_entail_wit_1_1"
  and proof_of_modular_mul_entail_wit_1_2: "modular_mul_entail_wit_1_2"
  and proof_of_modular_mul_entail_wit_2_1: "modular_mul_entail_wit_2_1"
  and proof_of_modular_mul_entail_wit_2_2: "modular_mul_entail_wit_2_2"
  and proof_of_modular_mul_entail_wit_2_3: "modular_mul_entail_wit_2_3"
  and proof_of_modular_mul_entail_wit_2_4: "modular_mul_entail_wit_2_4"
  and proof_of_modular_mul_return_wit_1: "modular_mul_return_wit_1"
  and proof_of_modular_mul_return_wit_2: "modular_mul_return_wit_2"

end
