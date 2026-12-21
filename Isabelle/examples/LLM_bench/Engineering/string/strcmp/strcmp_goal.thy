theory strcmp_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_string.Stdlib_StringLib" "Strategy_string.string_strategy_goal" "strcmp_c_program"
begin

named_theorems strcmp_goal_vc_proofs "Primary VC proofs"

locale strcmp_goal_Operations = QCP32BE_Operations  + CEnv strcmp_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> strcmp_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

abbreviation strcmp_safety_wit_1 :: "bool" where
  "strcmp_safety_wit_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strcmp_safety_wit_2 :: "bool" where
  "strcmp_safety_wit_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strcmp_safety_wit_3 :: "bool" where
  "strcmp_safety_wit_3 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation strcmp_safety_wit_4 :: "bool" where
  "strcmp_safety_wit_4 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation strcmp_safety_wit_5 :: "bool" where
  "strcmp_safety_wit_5 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id644::int. (((0 <= k_id644) & (k_id644 < i)) \<longrightarrow> ((Znth k_id644 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id644 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p)))))"

abbreviation strcmp_safety_wit_5_split_goal_1 :: "bool" where
  "strcmp_safety_wit_5_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation strcmp_safety_wit_5_split_goal_2 :: "bool" where
  "strcmp_safety_wit_5_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))"

abbreviation strcmp_safety_wit_6 :: "bool" where
  "strcmp_safety_wit_6 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id648::int. (((0 <= k_id648) & (k_id648 < i)) \<longrightarrow> ((Znth k_id648 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id648 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p)))))"

abbreviation strcmp_safety_wit_6_split_goal_1 :: "bool" where
  "strcmp_safety_wit_6_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation strcmp_safety_wit_6_split_goal_2 :: "bool" where
  "strcmp_safety_wit_6_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))"

abbreviation strcmp_entail_wit_1 :: "bool" where
  "strcmp_entail_wit_1 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(valid_string str1)\<rceil>\<^sub>p &&
  \<lceil>(valid_string str2)\<rceil>\<^sub>p &&
  \<lceil>((string_length str1 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length str2 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str1 :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int))))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id652::int. (((0 <= k_id652) & (k_id652 < 0)) \<longrightarrow> ((Znth k_id652 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id652 (c_string str2 :: (int list)) (0::int) :: int))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str1 :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strcmp_entail_wit_1_split_goal_1 :: "bool" where
  "strcmp_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int))))))"

abbreviation strcmp_entail_wit_1_split_goal_2 :: "bool" where
  "strcmp_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= (string_length str2 :: int))))"

abbreviation strcmp_entail_wit_1_split_goal_3 :: "bool" where
  "strcmp_entail_wit_1_split_goal_3 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= (string_length str1 :: int))))"

abbreviation strcmp_entail_wit_2 :: "bool" where
  "strcmp_entail_wit_2 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(valid_string str1)\<rceil>\<^sub>p &&
  \<lceil>(valid_string str2)\<rceil>\<^sub>p &&
  \<lceil>((string_length str1 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length str2 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str1 :: int))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id655::int. (((0 <= k_id655) & (k_id655 < (i + 1))) \<longrightarrow> ((Znth k_id655 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id655 (c_string str2 :: (int list)) (0::int) :: int))))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id656::int. (((0 <= k_id656) & (k_id656 < i)) \<longrightarrow> ((Znth k_id656 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id656 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((i + 1) <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str1 :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strcmp_entail_wit_2_split_goal_1 :: "bool" where
  "strcmp_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((i + 1) <= (string_length str2 :: int))))"

abbreviation strcmp_entail_wit_2_split_goal_2 :: "bool" where
  "strcmp_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((i + 1) <= (string_length str1 :: int))))"

abbreviation strcmp_return_wit_1 :: "bool" where
  "strcmp_return_wit_1 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(strcmp_result str1 str2 ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id660::int. (((0 <= k_id660) & (k_id660 < i)) \<longrightarrow> ((Znth k_id660 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id660 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(strcmp_result str1 str2 (0 - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strcmp_return_wit_1_split_goal_1 :: "bool" where
  "strcmp_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      (strcmp_result str1 str2 (0 - (Znth i (c_string str2 :: (int list)) 0)))))"

abbreviation strcmp_return_wit_2 :: "bool" where
  "strcmp_return_wit_2 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(strcmp_result str1 str2 ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id663::int. (((0 <= k_id663) & (k_id663 < i)) \<longrightarrow> ((Znth k_id663 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id663 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(strcmp_result str1 str2 ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strcmp_return_wit_2_split_goal_1 :: "bool" where
  "strcmp_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      (strcmp_result str1 str2 ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))))"

abbreviation strncmp_safety_wit_1 :: "bool" where
  "strncmp_safety_wit_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_2 :: "bool" where
  "strncmp_safety_wit_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_3 :: "bool" where
  "strncmp_safety_wit_3 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_4 :: "bool" where
  "strncmp_safety_wit_4 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_5 :: "bool" where
  "strncmp_safety_wit_5 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_6 :: "bool" where
  "strncmp_safety_wit_6 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_7 :: "bool" where
  "strncmp_safety_wit_7 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_8 :: "bool" where
  "strncmp_safety_wit_8 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_9 :: "bool" where
  "strncmp_safety_wit_9 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id673::int. (((0 <= k_id673) & (k_id673 < i)) \<longrightarrow> ((Znth k_id673 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id673 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p)))))"

abbreviation strncmp_safety_wit_9_split_goal_1 :: "bool" where
  "strncmp_safety_wit_9_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_9_split_goal_2 :: "bool" where
  "strncmp_safety_wit_9_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_10 :: "bool" where
  "strncmp_safety_wit_10 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id677::int. (((0 <= k_id677) & (k_id677 < i)) \<longrightarrow> ((Znth k_id677 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id677 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p)))))"

abbreviation strncmp_safety_wit_10_split_goal_1 :: "bool" where
  "strncmp_safety_wit_10_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_10_split_goal_2 :: "bool" where
  "strncmp_safety_wit_10_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s1'') # PTR |-> s1)
  ** ((cenv_variable_address qcp_selected_env ''s2'') # PTR |-> s2)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))"

abbreviation strncmp_entail_wit_1 :: "bool" where
  "strncmp_entail_wit_1 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(valid_string str1)\<rceil>\<^sub>p &&
  \<lceil>(valid_string str2)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length str1 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length str2 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str1 :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int))))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (n::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id681::int. (((0 <= k_id681) & (k_id681 < 0)) \<longrightarrow> ((Znth k_id681 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id681 (c_string str2 :: (int list)) (0::int) :: int))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str1 :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncmp_entail_wit_1_split_goal_1 :: "bool" where
  "strncmp_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int))))))"

abbreviation strncmp_entail_wit_1_split_goal_2 :: "bool" where
  "strncmp_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= (string_length str2 :: int))))"

abbreviation strncmp_entail_wit_1_split_goal_3 :: "bool" where
  "strncmp_entail_wit_1_split_goal_3 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= (string_length str1 :: int))))"

abbreviation strncmp_entail_wit_2 :: "bool" where
  "strncmp_entail_wit_2 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(valid_string str1)\<rceil>\<^sub>p &&
  \<lceil>(valid_string str2)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length str1 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length str2 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str1 :: int))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id684::int. (((0 <= k_id684) & (k_id684 < (i + 1))) \<longrightarrow> ((Znth k_id684 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id684 (c_string str2 :: (int list)) (0::int) :: int))))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id685::int. (((0 <= k_id685) & (k_id685 < i)) \<longrightarrow> ((Znth k_id685 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id685 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((i + 1) <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str1 :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncmp_entail_wit_2_split_goal_1 :: "bool" where
  "strncmp_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((i + 1) <= (string_length str2 :: int))))"

abbreviation strncmp_entail_wit_2_split_goal_2 :: "bool" where
  "strncmp_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((i + 1) <= (string_length str1 :: int))))"

abbreviation strncmp_return_wit_1 :: "bool" where
  "strncmp_return_wit_1 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(strncmp_result str1 str2 n ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id689::int. (((0 <= k_id689) & (k_id689 < i)) \<longrightarrow> ((Znth k_id689 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id689 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(strncmp_result str1 str2 n (0 - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncmp_return_wit_1_split_goal_1 :: "bool" where
  "strncmp_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      (strncmp_result str1 str2 n (0 - (Znth i (c_string str2 :: (int list)) 0)))))"

abbreviation strncmp_return_wit_2 :: "bool" where
  "strncmp_return_wit_2 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(strncmp_result str1 str2 n ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id692::int. (((0 <= k_id692) & (k_id692 < i)) \<longrightarrow> ((Znth k_id692 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id692 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(strncmp_result str1 str2 n ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncmp_return_wit_2_split_goal_1 :: "bool" where
  "strncmp_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      (strncmp_result str1 str2 n ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))))"

abbreviation strncmp_return_wit_3 :: "bool" where
  "strncmp_return_wit_3 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(strncmp_result str1 str2 n (0::int))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id695::int. (((0 <= k_id695) & (k_id695 < i)) \<longrightarrow> ((Znth k_id695 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id695 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(strncmp_result str1 str2 n (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncmp_return_wit_3_split_goal_1 :: "bool" where
  "strncmp_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      (strncmp_result str1 str2 n (0::int))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["strncmp_result", "strcmp_result", "Znth", "INT_MAX", "Stdlib_StringLib.valid_string", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + strcmp_goal_Operations  + qcp_strategy_1: string_strategy_goal.string_Strategy_Correct 
+
  assumes proof_of_strcmp_safety_wit_1: "strcmp_safety_wit_1"
  and proof_of_strcmp_safety_wit_2: "strcmp_safety_wit_2"
  and proof_of_strcmp_safety_wit_3: "strcmp_safety_wit_3"
  and proof_of_strcmp_safety_wit_4: "strcmp_safety_wit_4"
  and proof_of_strcmp_safety_wit_5: "strcmp_safety_wit_5"
  and proof_of_strcmp_safety_wit_6: "strcmp_safety_wit_6"
  and proof_of_strcmp_entail_wit_1: "strcmp_entail_wit_1"
  and proof_of_strcmp_entail_wit_2: "strcmp_entail_wit_2"
  and proof_of_strcmp_return_wit_1: "strcmp_return_wit_1"
  and proof_of_strcmp_return_wit_2: "strcmp_return_wit_2"
  and proof_of_strncmp_safety_wit_1: "strncmp_safety_wit_1"
  and proof_of_strncmp_safety_wit_2: "strncmp_safety_wit_2"
  and proof_of_strncmp_safety_wit_3: "strncmp_safety_wit_3"
  and proof_of_strncmp_safety_wit_4: "strncmp_safety_wit_4"
  and proof_of_strncmp_safety_wit_5: "strncmp_safety_wit_5"
  and proof_of_strncmp_safety_wit_6: "strncmp_safety_wit_6"
  and proof_of_strncmp_safety_wit_7: "strncmp_safety_wit_7"
  and proof_of_strncmp_safety_wit_8: "strncmp_safety_wit_8"
  and proof_of_strncmp_safety_wit_9: "strncmp_safety_wit_9"
  and proof_of_strncmp_safety_wit_10: "strncmp_safety_wit_10"
  and proof_of_strncmp_entail_wit_1: "strncmp_entail_wit_1"
  and proof_of_strncmp_entail_wit_2: "strncmp_entail_wit_2"
  and proof_of_strncmp_return_wit_1: "strncmp_return_wit_1"
  and proof_of_strncmp_return_wit_2: "strncmp_return_wit_2"
  and proof_of_strncmp_return_wit_3: "strncmp_return_wit_3"

end
