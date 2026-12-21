theory Always_pos_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Always_pos_lib"
begin

named_theorems Always_pos_goal_vc_proofs "Primary VC proofs"

locale Always_pos_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation Always_positive_simple_safety_wit_1 :: "bool" where
  "Always_positive_simple_safety_wit_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_simple_safety_wit_2 :: "bool" where
  "Always_positive_simple_safety_wit_2 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((a = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_simple_safety_wit_3 :: "bool" where
  "Always_positive_simple_safety_wit_3 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''delta2''))
  ** (undef_store_int64 (cenv_variable_address qcp_selected_env ''delta1''))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(((b * b) ~= (-9223372036854775808)) | ((4::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((4::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_simple_safety_wit_4 :: "bool" where
  "Always_positive_simple_safety_wit_4 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''delta2''))
  ** (undef_store_int64 (cenv_variable_address qcp_selected_env ''delta1''))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>((b * b) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (b * b))\<rceil>\<^sub>p))))"

abbreviation Always_positive_simple_safety_wit_5 :: "bool" where
  "Always_positive_simple_safety_wit_5 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''delta2''))
  ** (undef_store_int64 (cenv_variable_address qcp_selected_env ''delta1''))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(4 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 4)\<rceil>\<^sub>p))))"

abbreviation Always_positive_simple_safety_wit_6 :: "bool" where
  "Always_positive_simple_safety_wit_6 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''delta2''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') ((b * b) \<div> 4))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>((a * c) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (a * c))\<rceil>\<^sub>p))))"

abbreviation Always_positive_simple_safety_wit_7 :: "bool" where
  "Always_positive_simple_safety_wit_7 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((((b * b) \<div> 4) >= (a * c)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') (a * c))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') ((b * b) \<div> 4))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_simple_safety_wit_8 :: "bool" where
  "Always_positive_simple_safety_wit_8 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((((b * b) \<div> 4) < (a * c)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') (a * c))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') ((b * b) \<div> 4))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_simple_safety_wit_9 :: "bool" where
  "Always_positive_simple_safety_wit_9 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((a > 0) \<longrightarrow>
      (((b * b) \<div> 4) < (a * c)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') (a * c))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') ((b * b) \<div> 4))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation Always_positive_simple_safety_wit_10 :: "bool" where
  "Always_positive_simple_safety_wit_10 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((a <= 0) \<longrightarrow>
      (((b * b) \<div> 4) < (a * c)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') (a * c))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') ((b * b) \<div> 4))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_simple_return_wit_1 :: "bool" where
  "Always_positive_simple_return_wit_1 \<equiv>
    (
(\<forall> (a::int) (b::int) (c::int).
      ((a <= 0) \<longrightarrow>
      (((b * b) \<div> 4) < (a * c)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (c::int).
      ((a <= 0) \<longrightarrow>
      (((b * b) \<div> 4) < (a * c)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation Always_positive_simple_return_wit_1_split_goal_1 :: "bool" where
  "Always_positive_simple_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((a <= 0) \<longrightarrow>
      (((b * b) \<div> 4) < (a * c)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      (0 = (Always_pos a b c :: int))))"

abbreviation Always_positive_simple_return_wit_2 :: "bool" where
  "Always_positive_simple_return_wit_2 \<equiv>
    (
(\<forall> (a::int) (b::int) (c::int).
      ((a > 0) \<longrightarrow>
      (((b * b) \<div> 4) < (a * c)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (c::int).
      ((a > 0) \<longrightarrow>
      (((b * b) \<div> 4) < (a * c)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation Always_positive_simple_return_wit_2_split_goal_1 :: "bool" where
  "Always_positive_simple_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((a > 0) \<longrightarrow>
      (((b * b) \<div> 4) < (a * c)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      (1 = (Always_pos a b c :: int))))"

abbreviation Always_positive_simple_return_wit_3 :: "bool" where
  "Always_positive_simple_return_wit_3 \<equiv>
    (
(\<forall> (a::int) (b::int) (c::int).
      ((((b * b) \<div> 4) >= (a * c)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (c::int).
      ((((b * b) \<div> 4) >= (a * c)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation Always_positive_simple_return_wit_3_split_goal_1 :: "bool" where
  "Always_positive_simple_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((((b * b) \<div> 4) >= (a * c)) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      (0 = (Always_pos a b c :: int))))"

abbreviation Always_positive_simple_return_wit_4 :: "bool" where
  "Always_positive_simple_return_wit_4 \<equiv>
    (
(\<forall> (a::int) (b::int) (c::int).
      ((a = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (c::int).
      ((a = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Always_pos (0::int) b c :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation Always_positive_simple_return_wit_4_split_goal_1 :: "bool" where
  "Always_positive_simple_return_wit_4_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((a = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      (0 = (Always_pos (0::int) b c :: int))))"

abbreviation Always_positive_safety_wit_1 :: "bool" where
  "Always_positive_safety_wit_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_2 :: "bool" where
  "Always_positive_safety_wit_2 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((a = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_3 :: "bool" where
  "Always_positive_safety_wit_3 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |->_)
  ** (undef_store_int64 (cenv_variable_address qcp_selected_env ''delta2''))
  ** (undef_store_int64 (cenv_variable_address qcp_selected_env ''delta1''))
  ** (undef_store_int64 (cenv_variable_address qcp_selected_env ''delta0''))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>((b * b) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (b * b))\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_4 :: "bool" where
  "Always_positive_safety_wit_4 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |->_)
  ** (undef_store_int64 (cenv_variable_address qcp_selected_env ''delta2''))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') (b * b))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') (b * b))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>((a * c) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (a * c))\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_5 :: "bool" where
  "Always_positive_safety_wit_5 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |->_)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') (a * c))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') (b * b))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') (b * b))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_6 :: "bool" where
  "Always_positive_safety_wit_6 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      (((a * c) <= 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |->_)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') (a * c))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') (b * b))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') (b * b))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_7 :: "bool" where
  "Always_positive_safety_wit_7 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      (((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |->_)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') (a * c))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') (b * b))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') (b * b))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(4 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 4)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_8 :: "bool" where
  "Always_positive_safety_wit_8 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      ((delta2 <= delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') delta0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') delta2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') delta1)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>((delta1 - delta2) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (delta1 - delta2))\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_9 :: "bool" where
  "Always_positive_safety_wit_9 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      ((delta2 <= delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') delta0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') delta2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') (delta1 - delta2))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>((d - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (d - 1))\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_10 :: "bool" where
  "Always_positive_safety_wit_10 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      ((delta2 <= delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') delta0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') delta2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') (delta1 - delta2))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_11 :: "bool" where
  "Always_positive_safety_wit_11 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      ((delta2 <= delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> (d - 1))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') delta0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') delta2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') (delta1 - delta2))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_12 :: "bool" where
  "Always_positive_safety_wit_12 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      (((d - 1) = 0) \<longrightarrow>
      (delta2 <= delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> (d - 1))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') delta0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') delta2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') (delta1 - delta2))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_13 :: "bool" where
  "Always_positive_safety_wit_13 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      (((delta1 - delta2) < 0) \<longrightarrow>
      ((d - 1) = 0) \<longrightarrow>
      (delta2 <= delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> (d - 1))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') delta0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') delta2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') (delta1 - delta2))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_14 :: "bool" where
  "Always_positive_safety_wit_14 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      (((delta1 - delta2) >= 0) \<longrightarrow>
      ((d - 1) = 0) \<longrightarrow>
      (delta2 <= delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> (d - 1))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') delta0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') delta2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') (delta1 - delta2))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_15 :: "bool" where
  "Always_positive_safety_wit_15 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      (((a * c) <= 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> 0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') (a * c))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') (b * b))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') (b * b))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_16 :: "bool" where
  "Always_positive_safety_wit_16 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      ((delta2 > delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') delta0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') delta2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') delta1)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_17 :: "bool" where
  "Always_positive_safety_wit_17 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      (((delta1 - delta2) >= 0) \<longrightarrow>
      ((d - 1) = 0) \<longrightarrow>
      (delta2 <= delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> 0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') delta0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') delta2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') (delta1 - delta2))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_18 :: "bool" where
  "Always_positive_safety_wit_18 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      ((d = 0) \<longrightarrow>
      (delta2 > delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') delta0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') delta2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') delta1)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_19 :: "bool" where
  "Always_positive_safety_wit_19 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      (((a * c) <= 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> 0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') (a * c))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') (b * b))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') (b * b))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_20 :: "bool" where
  "Always_positive_safety_wit_20 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      (((delta1 - delta2) >= 0) \<longrightarrow>
      ((d - 1) = 0) \<longrightarrow>
      (delta2 <= delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> 0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') delta0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') delta2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') (delta1 - delta2))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_21 :: "bool" where
  "Always_positive_safety_wit_21 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      ((d ~= 0) \<longrightarrow>
      (delta2 > delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') delta0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') delta2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') delta1)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_22 :: "bool" where
  "Always_positive_safety_wit_22 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      ((a > 0) \<longrightarrow>
      (d ~= 0) \<longrightarrow>
      (delta2 > delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') delta0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') delta2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') delta1)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation Always_positive_safety_wit_23 :: "bool" where
  "Always_positive_safety_wit_23 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      ((a <= 0) \<longrightarrow>
      (d ~= 0) \<longrightarrow>
      (delta2 > delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # INT |-> d)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta0'') delta0)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta2'') delta2)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''delta1'') delta1)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation Always_positive_entail_wit_1 :: "bool" where
  "Always_positive_entail_wit_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      (((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((0::int) < 4)\<rceil>\<^sub>p &&
  \<lceil>((4::int) <= 4)\<rceil>\<^sub>p &&
  \<lceil>((b * b) = (b * b))\<rceil>\<^sub>p &&
  \<lceil>((a * c) = (a * c))\<rceil>\<^sub>p &&
  \<lceil>((b * b) = ((b * b) + ((4 - 4) * (a * c))))\<rceil>\<^sub>p &&
  \<lceil>((a * c) > 0)\<rceil>\<^sub>p &&
  \<lceil>(a ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < a)\<rceil>\<^sub>p &&
  \<lceil>(a <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < b)\<rceil>\<^sub>p &&
  \<lceil>(b <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < c)\<rceil>\<^sub>p &&
  \<lceil>(c <= INT_MAX)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation Always_positive_entail_wit_2 :: "bool" where
  "Always_positive_entail_wit_2 \<equiv>
    (
(\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      (((d - 1) ~= 0) \<longrightarrow>
      (delta2 <= delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 < (d - 1))\<rceil>\<^sub>p &&
  \<lceil>((d - 1) <= 4)\<rceil>\<^sub>p &&
  \<lceil>(delta0 = (b * b))\<rceil>\<^sub>p &&
  \<lceil>(delta2 = (a * c))\<rceil>\<^sub>p &&
  \<lceil>(delta0 = ((delta1 - delta2) + ((4 - (d - 1)) * delta2)))\<rceil>\<^sub>p &&
  \<lceil>((a * c) > 0)\<rceil>\<^sub>p &&
  \<lceil>(a ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < a)\<rceil>\<^sub>p &&
  \<lceil>(a <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < b)\<rceil>\<^sub>p &&
  \<lceil>(b <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < c)\<rceil>\<^sub>p &&
  \<lceil>(c <= INT_MAX)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      (((d - 1) ~= 0) \<longrightarrow>
      (delta2 <= delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((b * b) = ((delta1 - (a * c)) + ((4 - (d - 1)) * (a * c))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation Always_positive_entail_wit_2_split_goal_1 :: "bool" where
  "Always_positive_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      (((d - 1) ~= 0) \<longrightarrow>
      (delta2 <= delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((b * b) = ((delta1 - (a * c)) + ((4 - (d - 1)) * (a * c))))))"

abbreviation Always_positive_return_wit_1 :: "bool" where
  "Always_positive_return_wit_1 \<equiv>
    (
(\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      ((a <= 0) \<longrightarrow>
      (d ~= 0) \<longrightarrow>
      (delta2 > delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      ((a <= 0) \<longrightarrow>
      (d ~= 0) \<longrightarrow>
      (delta2 > delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation Always_positive_return_wit_1_split_goal_1 :: "bool" where
  "Always_positive_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      ((a <= 0) \<longrightarrow>
      (d ~= 0) \<longrightarrow>
      (delta2 > delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      (0 = (Always_pos a b c :: int))))"

abbreviation Always_positive_return_wit_2 :: "bool" where
  "Always_positive_return_wit_2 \<equiv>
    (
(\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      ((a > 0) \<longrightarrow>
      (d ~= 0) \<longrightarrow>
      (delta2 > delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      ((a > 0) \<longrightarrow>
      (d ~= 0) \<longrightarrow>
      (delta2 > delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation Always_positive_return_wit_2_split_goal_1 :: "bool" where
  "Always_positive_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      ((a > 0) \<longrightarrow>
      (d ~= 0) \<longrightarrow>
      (delta2 > delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      (1 = (Always_pos a b c :: int))))"

abbreviation Always_positive_return_wit_3 :: "bool" where
  "Always_positive_return_wit_3 \<equiv>
    (
(\<forall> (a::int) (b::int) (c::int).
      (((a * c) <= 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (c::int).
      (((a * c) <= 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation Always_positive_return_wit_3_split_goal_1 :: "bool" where
  "Always_positive_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      (((a * c) <= 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      (0 = (Always_pos a b c :: int))))"

abbreviation Always_positive_return_wit_4 :: "bool" where
  "Always_positive_return_wit_4 \<equiv>
    (
(\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      (((delta1 - delta2) >= 0) \<longrightarrow>
      ((d - 1) = 0) \<longrightarrow>
      (delta2 <= delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      (((delta1 - delta2) >= 0) \<longrightarrow>
      ((d - 1) = 0) \<longrightarrow>
      (delta2 <= delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation Always_positive_return_wit_4_split_goal_1 :: "bool" where
  "Always_positive_return_wit_4_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int) (d::int) (delta0::int) (delta2::int) (delta1::int).
      (((delta1 - delta2) >= 0) \<longrightarrow>
      ((d - 1) = 0) \<longrightarrow>
      (delta2 <= delta1) \<longrightarrow>
      (0 < d) \<longrightarrow>
      (d <= 4) \<longrightarrow>
      (delta0 = (b * b)) \<longrightarrow>
      (delta2 = (a * c)) \<longrightarrow>
      (delta0 = (delta1 + ((4 - d) * delta2))) \<longrightarrow>
      ((a * c) > 0) \<longrightarrow>
      (a ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      (0 = (Always_pos a b c :: int))))"

abbreviation Always_positive_return_wit_5 :: "bool" where
  "Always_positive_return_wit_5 \<equiv>
    (
(\<forall> (a::int) (b::int) (c::int).
      ((a = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Always_pos a b c :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (c::int).
      ((a = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Always_pos (0::int) b c :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation Always_positive_return_wit_5_split_goal_1 :: "bool" where
  "Always_positive_return_wit_5_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((a = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      (0 = (Always_pos (0::int) b c :: int))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Always_pos", "INT_MAX", "INT_MIN"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + Always_pos_goal_Operations 
+
  assumes proof_of_Always_positive_simple_safety_wit_1: "Always_positive_simple_safety_wit_1"
  and proof_of_Always_positive_simple_safety_wit_2: "Always_positive_simple_safety_wit_2"
  and proof_of_Always_positive_simple_safety_wit_3: "Always_positive_simple_safety_wit_3"
  and proof_of_Always_positive_simple_safety_wit_4: "Always_positive_simple_safety_wit_4"
  and proof_of_Always_positive_simple_safety_wit_5: "Always_positive_simple_safety_wit_5"
  and proof_of_Always_positive_simple_safety_wit_6: "Always_positive_simple_safety_wit_6"
  and proof_of_Always_positive_simple_safety_wit_7: "Always_positive_simple_safety_wit_7"
  and proof_of_Always_positive_simple_safety_wit_8: "Always_positive_simple_safety_wit_8"
  and proof_of_Always_positive_simple_safety_wit_9: "Always_positive_simple_safety_wit_9"
  and proof_of_Always_positive_simple_safety_wit_10: "Always_positive_simple_safety_wit_10"
  and proof_of_Always_positive_simple_return_wit_1: "Always_positive_simple_return_wit_1"
  and proof_of_Always_positive_simple_return_wit_2: "Always_positive_simple_return_wit_2"
  and proof_of_Always_positive_simple_return_wit_3: "Always_positive_simple_return_wit_3"
  and proof_of_Always_positive_simple_return_wit_4: "Always_positive_simple_return_wit_4"
  and proof_of_Always_positive_safety_wit_1: "Always_positive_safety_wit_1"
  and proof_of_Always_positive_safety_wit_2: "Always_positive_safety_wit_2"
  and proof_of_Always_positive_safety_wit_3: "Always_positive_safety_wit_3"
  and proof_of_Always_positive_safety_wit_4: "Always_positive_safety_wit_4"
  and proof_of_Always_positive_safety_wit_5: "Always_positive_safety_wit_5"
  and proof_of_Always_positive_safety_wit_6: "Always_positive_safety_wit_6"
  and proof_of_Always_positive_safety_wit_7: "Always_positive_safety_wit_7"
  and proof_of_Always_positive_safety_wit_8: "Always_positive_safety_wit_8"
  and proof_of_Always_positive_safety_wit_9: "Always_positive_safety_wit_9"
  and proof_of_Always_positive_safety_wit_10: "Always_positive_safety_wit_10"
  and proof_of_Always_positive_safety_wit_11: "Always_positive_safety_wit_11"
  and proof_of_Always_positive_safety_wit_12: "Always_positive_safety_wit_12"
  and proof_of_Always_positive_safety_wit_13: "Always_positive_safety_wit_13"
  and proof_of_Always_positive_safety_wit_14: "Always_positive_safety_wit_14"
  and proof_of_Always_positive_safety_wit_15: "Always_positive_safety_wit_15"
  and proof_of_Always_positive_safety_wit_16: "Always_positive_safety_wit_16"
  and proof_of_Always_positive_safety_wit_17: "Always_positive_safety_wit_17"
  and proof_of_Always_positive_safety_wit_18: "Always_positive_safety_wit_18"
  and proof_of_Always_positive_safety_wit_19: "Always_positive_safety_wit_19"
  and proof_of_Always_positive_safety_wit_20: "Always_positive_safety_wit_20"
  and proof_of_Always_positive_safety_wit_21: "Always_positive_safety_wit_21"
  and proof_of_Always_positive_safety_wit_22: "Always_positive_safety_wit_22"
  and proof_of_Always_positive_safety_wit_23: "Always_positive_safety_wit_23"
  and proof_of_Always_positive_entail_wit_1: "Always_positive_entail_wit_1"
  and proof_of_Always_positive_entail_wit_2: "Always_positive_entail_wit_2"
  and proof_of_Always_positive_return_wit_1: "Always_positive_return_wit_1"
  and proof_of_Always_positive_return_wit_2: "Always_positive_return_wit_2"
  and proof_of_Always_positive_return_wit_3: "Always_positive_return_wit_3"
  and proof_of_Always_positive_return_wit_4: "Always_positive_return_wit_4"
  and proof_of_Always_positive_return_wit_5: "Always_positive_return_wit_5"

end
