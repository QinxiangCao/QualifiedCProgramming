theory P021_2030C_a_true_battle_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P021_2030C_a_true_battle_lib"
begin

named_theorems P021_2030C_a_true_battle_goal_vc_proofs "Primary VC proofs"

locale P021_2030C_a_true_battle_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int).
      ((n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int).
      ((n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(49 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 49)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int).
      (((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>((n - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (n - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int).
      (((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int).
      (((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(49 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 49)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int).
      (((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int).
      (((Znth (n - 1) (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int).
      (((Znth (n - 1) (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      ((n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      ((n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(49 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 49)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((Znth i (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((Znth i (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((Znth i (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(49 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 49)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_15 :: "bool" where
  "solver_safety_wit_15 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((Znth (i + 1) (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((Znth i (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16 :: "bool" where
  "solver_safety_wit_16 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((i + 1) >= n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_17 :: "bool" where
  "solver_safety_wit_17 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((Znth i (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_18 :: "bool" where
  "solver_safety_wit_18 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((Znth i (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_19 :: "bool" where
  "solver_safety_wit_19 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((Znth (i + 1) (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((Znth i (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_20 :: "bool" where
  "solver_safety_wit_20 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((Znth (i + 1) (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((Znth i (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (values::(int list)) (s::int) (n::int).
      (((Znth (n - 1) (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(2 <= (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((Zlength values) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 values 0) ~= 49)\<rceil>\<^sub>p &&
  \<lceil>((Znth ((Zlength values) - 1) values 0) ~= 49)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (n - 1))\<rceil>\<^sub>p &&
  \<lceil>(NoAdjacentOnesBefore values (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))))))) \<or>
(
(\<forall> (values::(int list)) (n::int).
      (((Znth (n - 1) (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i_id476::int. (((0 <= i_id476) & (i_id476 < (Zlength values))) \<longrightarrow> (((Znth i_id476 values 0) = 48) | ((Znth i_id476 values 0) = 49)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(NoAdjacentOnesBefore values (0::int))\<rceil>\<^sub>p &&
  \<lceil>((Znth (n - 1) values 0) ~= 49)\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 values 0) ~= 49)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int).
      (((Znth (n - 1) (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      (NoAdjacentOnesBefore values (0::int))))"

abbreviation solver_entail_wit_1_split_goal_2 :: "bool" where
  "solver_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (values::(int list)) (n::int).
      (((Znth (n - 1) (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      ((Znth (n - 1) values 0) ~= 49)))"

abbreviation solver_entail_wit_1_split_goal_3 :: "bool" where
  "solver_entail_wit_1_split_goal_3 \<equiv>
    (\<forall> (values::(int list)) (n::int).
      (((Znth (n - 1) (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49)))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((Znth i (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(2 <= (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((Zlength values) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id481::int. (((0 <= k_id481) & (k_id481 < (Zlength values))) \<longrightarrow> (((Znth k_id481 values 0) = 48) | ((Znth k_id481 values 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 values 0) ~= 49)\<rceil>\<^sub>p &&
  \<lceil>((Znth ((Zlength values) - 1) values 0) ~= 49)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (n - 1))\<rceil>\<^sub>p &&
  \<lceil>(NoAdjacentOnesBefore values (i + 1))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (i::int).
      (((Znth i (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k_id482::int. (((0 <= k_id482) & (k_id482 < (Zlength values))) \<longrightarrow> (((Znth k_id482 values 0) = 48) | ((Znth k_id482 values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(NoAdjacentOnesBefore values (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_1_split_goal_1 :: "bool" where
  "solver_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int) (i::int).
      (((Znth i (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      (NoAdjacentOnesBefore values (i + 1))))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((Znth (i + 1) (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((Znth i (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(2 <= (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((Zlength values) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id485::int. (((0 <= k_id485) & (k_id485 < (Zlength values))) \<longrightarrow> (((Znth k_id485 values 0) = 48) | ((Znth k_id485 values 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 values 0) ~= 49)\<rceil>\<^sub>p &&
  \<lceil>((Znth ((Zlength values) - 1) values 0) ~= 49)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (n - 1))\<rceil>\<^sub>p &&
  \<lceil>(NoAdjacentOnesBefore values (i + 1))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (i::int).
      (((Znth (i + 1) (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((Znth i (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k_id486::int. (((0 <= k_id486) & (k_id486 < (Zlength values))) \<longrightarrow> (((Znth k_id486 values 0) = 48) | ((Znth k_id486 values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(NoAdjacentOnesBefore values (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int) (i::int).
      (((Znth (i + 1) (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      ((Znth i (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      (NoAdjacentOnesBefore values (i + 1))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((i + 1) >= n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(Spec values (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (i::int).
      (((i + 1) >= n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k_id489::int. (((0 <= k_id489) & (k_id489 < (Zlength values))) \<longrightarrow> (((Znth k_id489 values 0) = 48) | ((Znth k_id489 values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec values (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int) (i::int).
      (((i + 1) >= n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      (Spec values (0::int))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((Znth (i + 1) (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((Znth i (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(Spec values (1::int))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (i::int).
      (((Znth (i + 1) (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((Znth i (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k_id492::int. (((0 <= k_id492) & (k_id492 < (Zlength values))) \<longrightarrow> (((Znth k_id492 values 0) = 48) | ((Znth k_id492 values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec values (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int) (i::int).
      (((Znth (i + 1) (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((Znth i (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      (Spec values (1::int))))"

abbreviation solver_return_wit_3 :: "bool" where
  "solver_return_wit_3 \<equiv>
    (
(\<forall> (values::(int list)) (s::int) (n::int).
      (((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(Spec values (1::int))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))))))) \<or>
(
(\<forall> (values::(int list)) (n::int).
      (((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i_id495::int. (((0 <= i_id495) & (i_id495 < (Zlength values))) \<longrightarrow> (((Znth i_id495 values 0) = 48) | ((Znth i_id495 values 0) = 49)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec values (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_3_split_goal_1 :: "bool" where
  "solver_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int).
      (((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      (Spec values (1::int))))"

abbreviation solver_return_wit_4 :: "bool" where
  "solver_return_wit_4 \<equiv>
    (
(\<forall> (values::(int list)) (s::int) (n::int).
      (((Znth (n - 1) (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(Spec values (1::int))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))))))) \<or>
(
(\<forall> (values::(int list)) (n::int).
      (((Znth (n - 1) (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i_id498::int. (((0 <= i_id498) & (i_id498 < (Zlength values))) \<longrightarrow> (((Znth i_id498 values 0) = 48) | ((Znth i_id498 values 0) = 49)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec values (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_4_split_goal_1 :: "bool" where
  "solver_return_wit_4_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int).
      (((Znth (n - 1) (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      (Spec values (1::int))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int).
      ((n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(2 <= (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((Zlength values) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id501::int. (((0 <= i_id501) & (i_id501 < (Zlength values))) \<longrightarrow> (((Znth i_id501 values 0) = 48) | ((Znth i_id501 values 0) = 49))))\<rceil>\<^sub>p
  &&  (store_char (s + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth 0 (values @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s (0::int) (0::int) (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int).
      (((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength values))) \<longrightarrow> (((Znth i values 0) = 48) | ((Znth i values 0) = 49)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>((Znth 0 (values @ ((0::int) # ([] :: int list))) 0) ~= 49)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(2 <= (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((Zlength values) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id503::int. (((0 <= i_id503) & (i_id503 < (Zlength values))) \<longrightarrow> (((Znth i_id503 values 0) = 48) | ((Znth i_id503 values 0) = 49))))\<rceil>\<^sub>p
  &&  (store_char (s + ((n - 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth (n - 1) (values @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s (n - 1) (0::int) (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(2 <= (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((Zlength values) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id505::int. (((0 <= k_id505) & (k_id505 < (Zlength values))) \<longrightarrow> (((Znth k_id505 values 0) = 48) | ((Znth k_id505 values 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 values 0) ~= 49)\<rceil>\<^sub>p &&
  \<lceil>((Znth ((Zlength values) - 1) values 0) ~= 49)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (n - 1))\<rceil>\<^sub>p &&
  \<lceil>(NoAdjacentOnesBefore values i)\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (values @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))))))"

abbreviation solver_partial_solve_wit_4 :: "bool" where
  "solver_partial_solve_wit_4 \<equiv>
    (\<forall> (values::(int list)) (s::int) (n::int) (i::int).
      (((Znth i (values @ ((0::int) # ([] :: int list))) 0) = 49) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (2 <= (Zlength values)) \<longrightarrow>
      ((Zlength values) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength values))) \<longrightarrow> (((Znth k values 0) = 48) | ((Znth k values 0) = 49)))) \<longrightarrow>
      ((Znth 0 values 0) ~= 49) \<longrightarrow>
      ((Znth ((Zlength values) - 1) values 0) ~= 49) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n - 1)) \<longrightarrow>
      (NoAdjacentOnesBefore values i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))) |-- (  \<lceil>((Znth i (values @ ((0::int) # ([] :: int list))) 0) = 49)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(2 <= (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>((Zlength values) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id507::int. (((0 <= k_id507) & (k_id507 < (Zlength values))) \<longrightarrow> (((Znth k_id507 values 0) = 48) | ((Znth k_id507 values 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 values 0) ~= 49)\<rceil>\<^sub>p &&
  \<lceil>((Znth ((Zlength values) - 1) values 0) ~= 49)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (n - 1))\<rceil>\<^sub>p &&
  \<lceil>(NoAdjacentOnesBefore values i)\<rceil>\<^sub>p
  &&  (store_char (s + ((i + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth (i + 1) (values @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s (i + 1) (0::int) (n + 1) (values @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "Spec", "NoAdjacentOnesBefore", "CharArray.undef_seg", "CharArray.full", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P021_2030C_a_true_battle_goal_Operations 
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
  and proof_of_solver_safety_wit_15: "solver_safety_wit_15"
  and proof_of_solver_safety_wit_16: "solver_safety_wit_16"
  and proof_of_solver_safety_wit_17: "solver_safety_wit_17"
  and proof_of_solver_safety_wit_18: "solver_safety_wit_18"
  and proof_of_solver_safety_wit_19: "solver_safety_wit_19"
  and proof_of_solver_safety_wit_20: "solver_safety_wit_20"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_return_wit_3: "solver_return_wit_3"
  and proof_of_solver_return_wit_4: "solver_return_wit_4"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"
  and proof_of_solver_partial_solve_wit_4: "solver_partial_solve_wit_4"

end
