theory P017_887A_div_64_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P017_887A_div_64_lib"
begin

named_theorems P017_887A_div_64_goal_vc_proofs "Primary VC proofs"

locale P017_887A_div_64_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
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
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> (((Znth i text 0) = 48) | ((Znth i text 0) = 49)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''zeros'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''seen_one'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (text::(int list)) (s::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> (((Znth i text 0) = 48) | ((Znth i text 0) = 49)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''seen_one'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (text::(int list)) (s::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> (((Znth i text 0) = 48) | ((Znth i text 0) = 49)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''zeros'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''seen_one'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''seen_one'') # INT |-> seen_one)
  ** ((cenv_variable_address qcp_selected_env ''zeros'') # INT |-> zeros)) |-- (  \<lceil>(49 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 49)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''seen_one'') # INT |-> seen_one)
  ** ((cenv_variable_address qcp_selected_env ''zeros'') # INT |-> zeros)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (seen_one ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''seen_one'') # INT |-> seen_one)
  ** ((cenv_variable_address qcp_selected_env ''zeros'') # INT |-> zeros)) |-- (  \<lceil>((zeros + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (zeros + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (seen_one ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''seen_one'') # INT |-> seen_one)
  ** ((cenv_variable_address qcp_selected_env ''zeros'') # INT |-> zeros)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''seen_one'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''zeros'') # INT |-> zeros)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''seen_one'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''zeros'') # INT |-> zeros)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (seen_one ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''seen_one'') # INT |-> seen_one)
  ** ((cenv_variable_address qcp_selected_env ''zeros'') # INT |-> (zeros + 1))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (seen_one ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''seen_one'') # INT |-> seen_one)
  ** ((cenv_variable_address qcp_selected_env ''zeros'') # INT |-> (zeros + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (seen_one = 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''seen_one'') # INT |-> seen_one)
  ** ((cenv_variable_address qcp_selected_env ''zeros'') # INT |-> zeros)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (seen_one = 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''seen_one'') # INT |-> seen_one)
  ** ((cenv_variable_address qcp_selected_env ''zeros'') # INT |-> zeros)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''seen_one'') # INT |-> seen_one)
  ** ((cenv_variable_address qcp_selected_env ''zeros'') # INT |-> zeros)) |-- (  \<lceil>(6 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 6)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (text::(int list)) (s::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> (((Znth i text 0) = 48) | ((Znth i text 0) = 49)))) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(PrefixScan (sublist (0::int) (0::int) text :: (int list)) (0::int) (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> i_id469::int. (((0 <= i_id469) & (i_id469 < (Zlength text))) \<longrightarrow> (((Znth i_id469 text 0) = 48) | ((Znth i_id469 text 0) = 49)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(PrefixScan (sublist (0::int) (0::int) text :: (int list)) (0::int) (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (text::(int list)).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> (((Znth i text 0) = 48) | ((Znth i text 0) = 49)))) \<longrightarrow>
      (PrefixScan (sublist (0::int) (0::int) text :: (int list)) (0::int) (0::int))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id472::int. (((0 <= j_id472) & (j_id472 < (Zlength text))) \<longrightarrow> (((Znth j_id472 text 0) = 48) | ((Znth j_id472 text 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= zeros)\<rceil>\<^sub>p &&
  \<lceil>(zeros <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(PrefixScan (sublist (0::int) (i + 1) text :: (int list)) (1::int) zeros)\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j_id473::int. (((0 <= j_id473) & (j_id473 < (Zlength text))) \<longrightarrow> (((Znth j_id473 text 0) = 48) | ((Znth j_id473 text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(PrefixScan (sublist (0::int) (i + 1) text :: (int list)) (1::int) zeros)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_1_split_goal_1 :: "bool" where
  "solver_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (PrefixScan (sublist (0::int) (i + 1) text :: (int list)) (1::int) zeros)))"

abbreviation solver_entail_wit_2_1_split_goal_2 :: "bool" where
  "solver_entail_wit_2_1_split_goal_2 \<equiv>
    (\<forall> (text::(int list)) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((i + 1) <= (Zlength text))))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (seen_one ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id477::int. (((0 <= j_id477) & (j_id477 < (Zlength text))) \<longrightarrow> (((Znth j_id477 text 0) = 48) | ((Znth j_id477 text 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(0 <= seen_one)\<rceil>\<^sub>p &&
  \<lceil>(seen_one <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (zeros + 1))\<rceil>\<^sub>p &&
  \<lceil>((zeros + 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(PrefixScan (sublist (0::int) (i + 1) text :: (int list)) seen_one (zeros + 1))\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j_id478::int. (((0 <= j_id478) & (j_id478 < (Zlength text))) \<longrightarrow> (((Znth j_id478 text 0) = 48) | ((Znth j_id478 text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (seen_one ~= 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(PrefixScan (sublist (0::int) (i + 1) text :: (int list)) seen_one (zeros + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (seen_one ~= 0) \<longrightarrow>
      (PrefixScan (sublist (0::int) (i + 1) text :: (int list)) seen_one (zeros + 1))))"

abbreviation solver_entail_wit_2_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_2_split_goal_2 \<equiv>
    (\<forall> (text::(int list)) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (seen_one ~= 0) \<longrightarrow>
      ((i + 1) <= (Zlength text))))"

abbreviation solver_entail_wit_2_3 :: "bool" where
  "solver_entail_wit_2_3 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (seen_one = 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id482::int. (((0 <= j_id482) & (j_id482 < (Zlength text))) \<longrightarrow> (((Znth j_id482 text 0) = 48) | ((Znth j_id482 text 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(0 <= seen_one)\<rceil>\<^sub>p &&
  \<lceil>(seen_one <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= zeros)\<rceil>\<^sub>p &&
  \<lceil>(zeros <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(PrefixScan (sublist (0::int) (i + 1) text :: (int list)) seen_one zeros)\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j_id483::int. (((0 <= j_id483) & (j_id483 < (Zlength text))) \<longrightarrow> (((Znth j_id483 text 0) = 48) | ((Znth j_id483 text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (seen_one = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(PrefixScan (sublist (0::int) (i + 1) text :: (int list)) (0::int) zeros)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_3_split_goal_1 :: "bool" where
  "solver_entail_wit_2_3_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (seen_one = 0) \<longrightarrow>
      (PrefixScan (sublist (0::int) (i + 1) text :: (int list)) (0::int) zeros)))"

abbreviation solver_entail_wit_2_3_split_goal_2 :: "bool" where
  "solver_entail_wit_2_3_split_goal_2 \<equiv>
    (\<forall> (text::(int list)) (i::int) (seen_one::int) (zeros::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (seen_one = 0) \<longrightarrow>
      ((i + 1) <= (Zlength text))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      ((zeros < 6) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(Spec text (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (i::int) (seen_one::int) (zeros::int).
      ((zeros < 6) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j_id487::int. (((0 <= j_id487) & (j_id487 < (Zlength text))) \<longrightarrow> (((Znth j_id487 text 0) = 48) | ((Znth j_id487 text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec text (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (i::int) (seen_one::int) (zeros::int).
      ((zeros < 6) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 0) \<longrightarrow>
      (Spec text (0::int))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      ((zeros >= 6) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(Spec text (1::int))\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (i::int) (seen_one::int) (zeros::int).
      ((zeros >= 6) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j_id490::int. (((0 <= j_id490) & (j_id490 < (Zlength text))) \<longrightarrow> (((Znth j_id490 text 0) = 48) | ((Znth j_id490 text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec text (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (i::int) (seen_one::int) (zeros::int).
      ((zeros >= 6) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 0) \<longrightarrow>
      (Spec text (1::int))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id493::int. (((0 <= j_id493) & (j_id493 < (Zlength text))) \<longrightarrow> (((Znth j_id493 text 0) = 48) | ((Znth j_id493 text 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(0 <= seen_one)\<rceil>\<^sub>p &&
  \<lceil>(seen_one <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= zeros)\<rceil>\<^sub>p &&
  \<lceil>(zeros <= i)\<rceil>\<^sub>p &&
  \<lceil>(PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros)\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (text @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (seen_one::int) (zeros::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength text))) \<longrightarrow> (((Znth j text 0) = 48) | ((Znth j text 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (0 <= seen_one) \<longrightarrow>
      (seen_one <= 1) \<longrightarrow>
      (0 <= zeros) \<longrightarrow>
      (zeros <= i) \<longrightarrow>
      (PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id495::int. (((0 <= j_id495) & (j_id495 < (Zlength text))) \<longrightarrow> (((Znth j_id495 text 0) = 48) | ((Znth j_id495 text 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(0 <= seen_one)\<rceil>\<^sub>p &&
  \<lceil>(seen_one <= 1)\<rceil>\<^sub>p &&
  \<lceil>(0 <= zeros)\<rceil>\<^sub>p &&
  \<lceil>(zeros <= i)\<rceil>\<^sub>p &&
  \<lceil>(PrefixScan (sublist (0::int) i text :: (int list)) seen_one zeros)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0)\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (text @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "Spec", "sublist", "PrefixScan", "CharArray.full", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P017_887A_div_64_goal_Operations 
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
  and proof_of_solver_safety_wit_14: "solver_safety_wit_14"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_entail_wit_2_3: "solver_entail_wit_2_3"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"

end
