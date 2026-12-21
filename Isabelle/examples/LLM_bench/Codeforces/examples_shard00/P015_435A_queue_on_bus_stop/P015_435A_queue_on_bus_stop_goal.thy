theory P015_435A_queue_on_bus_stop_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P015_435A_queue_on_bus_stop_lib"
begin

named_theorems P015_435A_queue_on_bus_stop_goal_vc_proofs "Primary VC proofs"

locale P015_435A_queue_on_bus_stop_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int).
      ((1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth i groups_data 0)) & ((Znth i groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''used'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''buses'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''groups'') # PTR |-> groups)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.full groups n groups_data)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int).
      ((1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth i groups_data 0)) & ((Znth i groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''buses'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''groups'') # PTR |-> groups)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.full groups n groups_data)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int).
      ((1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth i groups_data 0)) & ((Znth i groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''used'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''buses'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''groups'') # PTR |-> groups)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.full groups n groups_data)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      ((i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)
  ** ((cenv_variable_address qcp_selected_env ''groups'') # PTR |-> groups)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''buses'') # INT |-> buses)
  ** ((cenv_variable_address qcp_selected_env ''used'') # INT |-> used)) |-- (  \<lceil>((used + (Znth i groups_data 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (used + (Znth i groups_data 0)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) > capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)
  ** ((cenv_variable_address qcp_selected_env ''groups'') # PTR |-> groups)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''buses'') # INT |-> buses)
  ** ((cenv_variable_address qcp_selected_env ''used'') # INT |-> used)) |-- (  \<lceil>((buses + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (buses + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) > capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)
  ** ((cenv_variable_address qcp_selected_env ''groups'') # PTR |-> groups)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''buses'') # INT |-> buses)
  ** ((cenv_variable_address qcp_selected_env ''used'') # INT |-> used)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) > capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)
  ** ((cenv_variable_address qcp_selected_env ''groups'') # PTR |-> groups)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''buses'') # INT |-> (buses + 1))
  ** ((cenv_variable_address qcp_selected_env ''used'') # INT |-> used)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) > capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)
  ** ((cenv_variable_address qcp_selected_env ''groups'') # PTR |-> groups)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''buses'') # INT |-> (buses + 1))
  ** ((cenv_variable_address qcp_selected_env ''used'') # INT |-> 0)) |-- (  \<lceil>((0 + (Znth i groups_data 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (0 + (Znth i groups_data 0)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) <= capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)
  ** ((cenv_variable_address qcp_selected_env ''groups'') # PTR |-> groups)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''buses'') # INT |-> buses)
  ** ((cenv_variable_address qcp_selected_env ''used'') # INT |-> used)) |-- (  \<lceil>((used + (Znth i groups_data 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (used + (Znth i groups_data 0)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) > capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)
  ** ((cenv_variable_address qcp_selected_env ''groups'') # PTR |-> groups)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''buses'') # INT |-> (buses + 1))
  ** ((cenv_variable_address qcp_selected_env ''used'') # INT |-> (0 + (Znth i groups_data 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) > capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)
  ** ((cenv_variable_address qcp_selected_env ''groups'') # PTR |-> groups)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''buses'') # INT |-> (buses + 1))
  ** ((cenv_variable_address qcp_selected_env ''used'') # INT |-> (0 + (Znth i groups_data 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) <= capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)
  ** ((cenv_variable_address qcp_selected_env ''groups'') # PTR |-> groups)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''buses'') # INT |-> buses)
  ** ((cenv_variable_address qcp_selected_env ''used'') # INT |-> (used + (Znth i groups_data 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) <= capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)
  ** ((cenv_variable_address qcp_selected_env ''groups'') # PTR |-> groups)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''buses'') # INT |-> buses)
  ** ((cenv_variable_address qcp_selected_env ''used'') # INT |-> (used + (Znth i groups_data 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int).
      ((1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth i groups_data 0)) & ((Znth i groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)) |-- (  \<lceil>(1 <= (Zlength groups_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength groups_data) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength groups_data))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= (0 + 1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(GreedyPrefixState (sublist (0::int) (0::int) groups_data :: (int list)) capacity (1::int) (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full groups n groups_data)))))) \<or>
(
(\<forall> (groups_data::(int list)) (n::int) (capacity::int).
      ((1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> i_id480::int. (((0 <= i_id480) & (i_id480 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth i_id480 groups_data 0)) & ((Znth i_id480 groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(GreedyPrefixState (sublist (0::int) (0::int) groups_data :: (int list)) capacity (1::int) (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (groups_data::(int list)) (n::int) (capacity::int).
      ((1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth i groups_data 0)) & ((Znth i groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) (0::int) groups_data :: (int list)) capacity (1::int) (0::int))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) > capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)) |-- (  \<lceil>(1 <= (Zlength groups_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength groups_data) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id483::int. (((0 <= k_id483) & (k_id483 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id483 groups_data 0)) & ((Znth k_id483 groups_data 0) <= capacity))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength groups_data))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (buses + 1))\<rceil>\<^sub>p &&
  \<lceil>((buses + 1) <= ((i + 1) + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (0 + (Znth i groups_data 0)))\<rceil>\<^sub>p &&
  \<lceil>((0 + (Znth i groups_data 0)) <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(GreedyPrefixState (sublist (0::int) (i + 1) groups_data :: (int list)) capacity (buses + 1) (0 + (Znth i groups_data 0)))\<rceil>\<^sub>p
  &&  (IntArray.full groups n groups_data)))))) \<or>
(
(\<forall> (groups_data::(int list)) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) > capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k_id484::int. (((0 <= k_id484) & (k_id484 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id484 groups_data 0)) & ((Znth k_id484 groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(GreedyPrefixState (sublist (0::int) (i + 1) groups_data :: (int list)) capacity (buses + 1) (0 + (Znth i groups_data 0)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_1_split_goal_1 :: "bool" where
  "solver_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (groups_data::(int list)) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) > capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) (i + 1) groups_data :: (int list)) capacity (buses + 1) (0 + (Znth i groups_data 0)))))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) <= capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)) |-- (  \<lceil>(1 <= (Zlength groups_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength groups_data) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id487::int. (((0 <= k_id487) & (k_id487 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id487 groups_data 0)) & ((Znth k_id487 groups_data 0) <= capacity))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength groups_data))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= buses)\<rceil>\<^sub>p &&
  \<lceil>(buses <= ((i + 1) + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (used + (Znth i groups_data 0)))\<rceil>\<^sub>p &&
  \<lceil>((used + (Znth i groups_data 0)) <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(GreedyPrefixState (sublist (0::int) (i + 1) groups_data :: (int list)) capacity buses (used + (Znth i groups_data 0)))\<rceil>\<^sub>p
  &&  (IntArray.full groups n groups_data)))))) \<or>
(
(\<forall> (groups_data::(int list)) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) <= capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k_id488::int. (((0 <= k_id488) & (k_id488 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id488 groups_data 0)) & ((Znth k_id488 groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(GreedyPrefixState (sublist (0::int) (i + 1) groups_data :: (int list)) capacity buses (used + (Znth i groups_data 0)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (groups_data::(int list)) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) <= capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) (i + 1) groups_data :: (int list)) capacity buses (used + (Znth i groups_data 0)))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      ((i >= n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)) |-- (  \<lceil>(Spec capacity groups_data buses)\<rceil>\<^sub>p
  &&  (IntArray.full groups n groups_data)))))) \<or>
(
(\<forall> (groups_data::(int list)) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      ((i >= n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k_id491::int. (((0 <= k_id491) & (k_id491 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id491 groups_data 0)) & ((Znth k_id491 groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec capacity groups_data buses)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (groups_data::(int list)) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      ((i >= n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      (Spec capacity groups_data buses)))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      ((i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength groups_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength groups_data) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id494::int. (((0 <= k_id494) & (k_id494 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id494 groups_data 0)) & ((Znth k_id494 groups_data 0) <= capacity))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength groups_data))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= buses)\<rceil>\<^sub>p &&
  \<lceil>(buses <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= used)\<rceil>\<^sub>p &&
  \<lceil>(used <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used)\<rceil>\<^sub>p
  &&  ((groups + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i groups_data 0))
  ** (IntArray.missing_i groups i (0::int) n groups_data)))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) > capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)) |-- (  \<lceil>((used + (Znth i groups_data 0)) > capacity)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength groups_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength groups_data) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id496::int. (((0 <= k_id496) & (k_id496 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id496 groups_data 0)) & ((Znth k_id496 groups_data 0) <= capacity))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength groups_data))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= buses)\<rceil>\<^sub>p &&
  \<lceil>(buses <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= used)\<rceil>\<^sub>p &&
  \<lceil>(used <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used)\<rceil>\<^sub>p
  &&  ((groups + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i groups_data 0))
  ** (IntArray.missing_i groups i (0::int) n groups_data)))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int) (i::int) (buses::int) (used::int).
      (((used + (Znth i groups_data 0)) <= capacity) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k groups_data 0)) & ((Znth k groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= buses) \<longrightarrow>
      (buses <= (i + 1)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= capacity) \<longrightarrow>
      (GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used) \<longrightarrow>
      ((  (IntArray.full groups n groups_data)) |-- (  \<lceil>((used + (Znth i groups_data 0)) <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength groups_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength groups_data) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(1 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id498::int. (((0 <= k_id498) & (k_id498 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id498 groups_data 0)) & ((Znth k_id498 groups_data 0) <= capacity))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength groups_data))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= buses)\<rceil>\<^sub>p &&
  \<lceil>(buses <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= used)\<rceil>\<^sub>p &&
  \<lceil>(used <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used)\<rceil>\<^sub>p
  &&  ((groups + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i groups_data 0))
  ** (IntArray.missing_i groups i (0::int) n groups_data)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "Spec", "sublist", "GreedyPrefixState", "IntArray.full", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P015_435A_queue_on_bus_stop_goal_Operations 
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
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"

end
