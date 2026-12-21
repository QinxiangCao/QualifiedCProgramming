theory strlen_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_string.Stdlib_StringLib" "Strategy_string.string_strategy_goal" "strlen_c_program"
begin

named_theorems strlen_goal_vc_proofs "Primary VC proofs"

locale strlen_goal_Operations = QCP32BE_Operations  + CEnv strlen_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> strlen_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

abbreviation strlen_safety_wit_1 :: "bool" where
  "strlen_safety_wit_1 \<equiv>
    (\<forall> (str::(int list)) (s::int).
      ((valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (store_string s str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strlen_safety_wit_2 :: "bool" where
  "strlen_safety_wit_2 \<equiv>
    (\<forall> (str::(int list)) (s::int) (i::int).
      ((valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (store_string s str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strlen_safety_wit_3 :: "bool" where
  "strlen_safety_wit_3 \<equiv>
    (\<forall> (str::(int list)) (s::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (store_string s str)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation strlen_safety_wit_4 :: "bool" where
  "strlen_safety_wit_4 \<equiv>
    (\<forall> (str::(int list)) (s::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (store_string s str)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation strlen_entail_wit_1 :: "bool" where
  "strlen_entail_wit_1 \<equiv>
    (
(\<forall> (str::(int list)) (s::int).
      ((valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      ((  (store_string s str)) |-- (  \<lceil>(valid_string str)\<rceil>\<^sub>p &&
  \<lceil>((string_length str :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p
  &&  (store_string s str)))))) \<or>
(
(\<forall> (str::(int list)).
      ((valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id620::int. (((0 <= k_id620) & (k_id620 < 0)) \<longrightarrow> ((Znth k_id620 str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strlen_entail_wit_1_split_goal_1 :: "bool" where
  "strlen_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (str::(int list)).
      ((valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0)))))"

abbreviation strlen_entail_wit_1_split_goal_2 :: "bool" where
  "strlen_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (str::(int list)).
      ((valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= (string_length str :: int))))"

abbreviation strlen_entail_wit_2 :: "bool" where
  "strlen_entail_wit_2 \<equiv>
    (
(\<forall> (str::(int list)) (s::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (store_string s str)) |-- (  \<lceil>(valid_string str)\<rceil>\<^sub>p &&
  \<lceil>((string_length str :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id623::int. (((0 <= k_id623) & (k_id623 < (i + 1))) \<longrightarrow> ((Znth k_id623 str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p
  &&  (store_string s str)))))) \<or>
(
(\<forall> (str::(int list)) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k_id624::int. (((0 <= k_id624) & (k_id624 < i)) \<longrightarrow> ((Znth k_id624 str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id625::int. (((0 <= k_id625) & (k_id625 < (i + 1))) \<longrightarrow> ((Znth k_id625 str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strlen_entail_wit_2_split_goal_1 :: "bool" where
  "strlen_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (str::(int list)) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      (\<forall> k_id627::int. (((0 <= k_id627) & (k_id627 < (i + 1))) \<longrightarrow> ((Znth k_id627 str (0::int) :: int) ~= 0)))))"

abbreviation strlen_entail_wit_2_split_goal_2 :: "bool" where
  "strlen_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (str::(int list)) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((i + 1) <= (string_length str :: int))))"

abbreviation strlen_return_wit_1 :: "bool" where
  "strlen_return_wit_1 \<equiv>
    (
(\<forall> (str::(int list)) (s::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (store_string s str)) |-- (  \<lceil>(i = (string_length str :: int))\<rceil>\<^sub>p
  &&  (store_string s str)))))) \<or>
(
(\<forall> (str::(int list)) (i::int).
      (((Znth i (c_string str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k_id630::int. (((0 <= k_id630) & (k_id630 < i)) \<longrightarrow> ((Znth k_id630 str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(i = (string_length str :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strlen_return_wit_1_split_goal_1 :: "bool" where
  "strlen_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (str::(int list)) (i::int).
      (((Znth i (c_string str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      (i = (string_length str :: int))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Znth", "INT_MAX", "Stdlib_StringLib.valid_string", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + strlen_goal_Operations  + qcp_strategy_1: string_strategy_goal.string_Strategy_Correct 
+
  assumes proof_of_strlen_safety_wit_1: "strlen_safety_wit_1"
  and proof_of_strlen_safety_wit_2: "strlen_safety_wit_2"
  and proof_of_strlen_safety_wit_3: "strlen_safety_wit_3"
  and proof_of_strlen_safety_wit_4: "strlen_safety_wit_4"
  and proof_of_strlen_entail_wit_1: "strlen_entail_wit_1"
  and proof_of_strlen_entail_wit_2: "strlen_entail_wit_2"
  and proof_of_strlen_return_wit_1: "strlen_return_wit_1"

end
