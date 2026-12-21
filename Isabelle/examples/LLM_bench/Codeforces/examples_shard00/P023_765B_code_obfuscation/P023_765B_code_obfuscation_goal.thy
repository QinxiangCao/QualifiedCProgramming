theory P023_765B_code_obfuscation_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P023_765B_code_obfuscation_lib"
begin

named_theorems P023_765B_code_obfuscation_goal_vc_proofs "Primary VC proofs"

locale P023_765B_code_obfuscation_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (text::(int list)) (s::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      ((  (undef_store_char (cenv_variable_address qcp_selected_env ''next''))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(97 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 97)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (text::(int list)) (s::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** (store_char (cenv_variable_address qcp_selected_env ''next'') 97)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) > next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_char (cenv_variable_address qcp_selected_env ''next'') next)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_char (cenv_variable_address qcp_selected_env ''next'') next)) |-- (  \<lceil>(122 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 122)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_char (cenv_variable_address qcp_selected_env ''next'') next)) |-- (  \<lceil>((next + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (next + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_char (cenv_variable_address qcp_selected_env ''next'') next)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_char (cenv_variable_address qcp_selected_env ''next'') (next + 1))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_char (cenv_variable_address qcp_selected_env ''next'') (next + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_char (cenv_variable_address qcp_selected_env ''next'') next)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_char (cenv_variable_address qcp_selected_env ''next'') next)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next >= 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_char (cenv_variable_address qcp_selected_env ''next'') next)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next >= 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_char (cenv_variable_address qcp_selected_env ''next'') next)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (store_char (cenv_variable_address qcp_selected_env ''next'') next)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (text::(int list)) (s::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 500)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((97::int) <= 97)\<rceil>\<^sub>p &&
  \<lceil>((97::int) <= 122)\<rceil>\<^sub>p &&
  \<lceil>(ObfuscationPrefixState text (0::int) (97::int))\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> i_id466::int. (((0 <= i_id466) & (i_id466 < (Zlength text))) \<longrightarrow> ((97 <= (Znth i_id466 text 0)) & ((Znth i_id466 text 0) <= 122)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ObfuscationPrefixState text (0::int) (97::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (text::(int list)).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (ObfuscationPrefixState text (0::int) (97::int))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 500)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id469::int. (((0 <= k_id469) & (k_id469 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id469 text 0)) & ((Znth k_id469 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(97 <= (next + 1))\<rceil>\<^sub>p &&
  \<lceil>((next + 1) <= 122)\<rceil>\<^sub>p &&
  \<lceil>(ObfuscationPrefixState text (i + 1) (next + 1))\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k_id470::int. (((0 <= k_id470) & (k_id470 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id470 text 0)) & ((Znth k_id470 text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ObfuscationPrefixState text (i + 1) (next + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_1_split_goal_1 :: "bool" where
  "solver_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (ObfuscationPrefixState text (i + 1) (next + 1))))"

abbreviation solver_entail_wit_2_1_split_goal_2 :: "bool" where
  "solver_entail_wit_2_1_split_goal_2 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((i + 1) <= (Zlength text))))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 500)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id474::int. (((0 <= k_id474) & (k_id474 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id474 text 0)) & ((Znth k_id474 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(97 <= next)\<rceil>\<^sub>p &&
  \<lceil>(next <= 122)\<rceil>\<^sub>p &&
  \<lceil>(ObfuscationPrefixState text (i + 1) next)\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k_id475::int. (((0 <= k_id475) & (k_id475 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id475 text 0)) & ((Znth k_id475 text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ObfuscationPrefixState text (i + 1) next)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (ObfuscationPrefixState text (i + 1) next)))"

abbreviation solver_entail_wit_2_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_2_split_goal_2 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((i + 1) <= (Zlength text))))"

abbreviation solver_entail_wit_2_3 :: "bool" where
  "solver_entail_wit_2_3 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next >= 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 500)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id479::int. (((0 <= k_id479) & (k_id479 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id479 text 0)) & ((Znth k_id479 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(97 <= next)\<rceil>\<^sub>p &&
  \<lceil>(next <= 122)\<rceil>\<^sub>p &&
  \<lceil>(ObfuscationPrefixState text (i + 1) next)\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (i::int) (next::int).
      ((next >= 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k_id480::int. (((0 <= k_id480) & (k_id480 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id480 text 0)) & ((Znth k_id480 text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ObfuscationPrefixState text (i + 1) next)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_3_split_goal_1 :: "bool" where
  "solver_entail_wit_2_3_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      ((next >= 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (ObfuscationPrefixState text (i + 1) next)))"

abbreviation solver_entail_wit_2_3_split_goal_2 :: "bool" where
  "solver_entail_wit_2_3_split_goal_2 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      ((next >= 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((i + 1) <= (Zlength text))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(Spec text (1::int))\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (i::int) (next::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k_id484::int. (((0 <= k_id484) & (k_id484 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id484 text 0)) & ((Znth k_id484 text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec text (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 0) \<longrightarrow>
      (Spec text (1::int))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) > next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(Spec text (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) > next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k_id487::int. (((0 <= k_id487) & (k_id487 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id487 text 0)) & ((Znth k_id487 text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec text (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) > next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (Spec text (0::int))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 500)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id490::int. (((0 <= k_id490) & (k_id490 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id490 text 0)) & ((Znth k_id490 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(97 <= next)\<rceil>\<^sub>p &&
  \<lceil>(next <= 122)\<rceil>\<^sub>p &&
  \<lceil>(ObfuscationPrefixState text i next)\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (text @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 500)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id492::int. (((0 <= k_id492) & (k_id492 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id492 text 0)) & ((Znth k_id492 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(97 <= next)\<rceil>\<^sub>p &&
  \<lceil>(next <= 122)\<rceil>\<^sub>p &&
  \<lceil>(ObfuscationPrefixState text i next)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0)\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (text @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 500)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id494::int. (((0 <= k_id494) & (k_id494 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id494 text 0)) & ((Znth k_id494 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(97 <= next)\<rceil>\<^sub>p &&
  \<lceil>(next <= 122)\<rceil>\<^sub>p &&
  \<lceil>(ObfuscationPrefixState text i next)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0)\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (text @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "Spec", "ObfuscationPrefixState", "CharArray.full", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P023_765B_code_obfuscation_goal_Operations 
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
  and proof_of_solver_safety_wit_11: "solver_safety_wit_11"
  and proof_of_solver_safety_wit_12: "solver_safety_wit_12"
  and proof_of_solver_safety_wit_13: "solver_safety_wit_13"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_entail_wit_2_3: "solver_entail_wit_2_3"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"

end
