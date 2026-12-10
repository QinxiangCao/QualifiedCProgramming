theory P015_435A_queue_on_bus_stop_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P015_435A_queue_on_bus_stop_lib"
begin

named_theorems P015_435A_queue_on_bus_stop_goal_vc_proofs "Primary VC proofs"

locale P015_435A_queue_on_bus_stop_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (groups_data::(int list)) (groups::int) (n::int) (capacity::int).
      ((1 <= (Zlength groups_data)) \<longrightarrow>
      ((Zlength groups_data) <= 100) \<longrightarrow>
      (1 <= capacity) \<longrightarrow>
      (capacity <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth i groups_data 0)) & ((Znth i groups_data 0) <= capacity)))) \<longrightarrow>
      (n = (Zlength groups_data)) \<longrightarrow>
      ((  (&(''used'') # INT |->_)
  ** (&(''buses'') # INT |-> 1)
  ** (&(''groups'') # PTR |-> groups)
  ** (&(''n'') # INT |-> n)
  ** (&(''capacity'') # INT |-> capacity)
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
      ((  (&(''buses'') # INT |->_)
  ** (&(''groups'') # PTR |-> groups)
  ** (&(''n'') # INT |-> n)
  ** (&(''capacity'') # INT |-> capacity)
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
      ((  (&(''i'') # INT |->_)
  ** (&(''used'') # INT |-> 0)
  ** (&(''buses'') # INT |-> 1)
  ** (&(''groups'') # PTR |-> groups)
  ** (&(''n'') # INT |-> n)
  ** (&(''capacity'') # INT |-> capacity)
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
  ** (&(''groups'') # PTR |-> groups)
  ** (&(''n'') # INT |-> n)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''buses'') # INT |-> buses)
  ** (&(''used'') # INT |-> used)) |-- (  \<lceil>((used + (Znth i groups_data 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''groups'') # PTR |-> groups)
  ** (&(''n'') # INT |-> n)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''buses'') # INT |-> buses)
  ** (&(''used'') # INT |-> used)) |-- (  \<lceil>((buses + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''groups'') # PTR |-> groups)
  ** (&(''n'') # INT |-> n)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''buses'') # INT |-> buses)
  ** (&(''used'') # INT |-> used)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''groups'') # PTR |-> groups)
  ** (&(''n'') # INT |-> n)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''buses'') # INT |-> (buses + 1))
  ** (&(''used'') # INT |-> used)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''groups'') # PTR |-> groups)
  ** (&(''n'') # INT |-> n)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''buses'') # INT |-> (buses + 1))
  ** (&(''used'') # INT |-> 0)) |-- (  \<lceil>((0 + (Znth i groups_data 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''groups'') # PTR |-> groups)
  ** (&(''n'') # INT |-> n)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''buses'') # INT |-> buses)
  ** (&(''used'') # INT |-> used)) |-- (  \<lceil>((used + (Znth i groups_data 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''groups'') # PTR |-> groups)
  ** (&(''n'') # INT |-> n)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''buses'') # INT |-> (buses + 1))
  ** (&(''used'') # INT |-> (0 + (Znth i groups_data 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''groups'') # PTR |-> groups)
  ** (&(''n'') # INT |-> n)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''buses'') # INT |-> (buses + 1))
  ** (&(''used'') # INT |-> (0 + (Znth i groups_data 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''groups'') # PTR |-> groups)
  ** (&(''n'') # INT |-> n)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''buses'') # INT |-> buses)
  ** (&(''used'') # INT |-> (used + (Znth i groups_data 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''groups'') # PTR |-> groups)
  ** (&(''n'') # INT |-> n)
  ** (&(''capacity'') # INT |-> capacity)
  ** (&(''i'') # INT |-> i)
  ** (&(''buses'') # INT |-> buses)
  ** (&(''used'') # INT |-> (used + (Znth i groups_data 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id431::int. (((0 <= i_id431) & (i_id431 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth i_id431 groups_data 0)) & ((Znth i_id431 groups_data 0) <= capacity)))) \<longrightarrow>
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
  \<lceil>(\<forall> k_id434::int. (((0 <= k_id434) & (k_id434 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id434 groups_data 0)) & ((Znth k_id434 groups_data 0) <= capacity))))\<rceil>\<^sub>p &&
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
      (\<forall> k_id435::int. (((0 <= k_id435) & (k_id435 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id435 groups_data 0)) & ((Znth k_id435 groups_data 0) <= capacity)))) \<longrightarrow>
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
  \<lceil>(\<forall> k_id438::int. (((0 <= k_id438) & (k_id438 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id438 groups_data 0)) & ((Znth k_id438 groups_data 0) <= capacity))))\<rceil>\<^sub>p &&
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
      (\<forall> k_id439::int. (((0 <= k_id439) & (k_id439 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id439 groups_data 0)) & ((Znth k_id439 groups_data 0) <= capacity)))) \<longrightarrow>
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
      (\<forall> k_id442::int. (((0 <= k_id442) & (k_id442 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id442 groups_data 0)) & ((Znth k_id442 groups_data 0) <= capacity)))) \<longrightarrow>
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
  \<lceil>(\<forall> k_id445::int. (((0 <= k_id445) & (k_id445 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id445 groups_data 0)) & ((Znth k_id445 groups_data 0) <= capacity))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength groups_data))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= buses)\<rceil>\<^sub>p &&
  \<lceil>(buses <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= used)\<rceil>\<^sub>p &&
  \<lceil>(used <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used)\<rceil>\<^sub>p
  &&  ((groups + (i * sizeof(INT))) # INT |-> (Znth i groups_data 0))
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
  \<lceil>(\<forall> k_id447::int. (((0 <= k_id447) & (k_id447 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id447 groups_data 0)) & ((Znth k_id447 groups_data 0) <= capacity))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength groups_data))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= buses)\<rceil>\<^sub>p &&
  \<lceil>(buses <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= used)\<rceil>\<^sub>p &&
  \<lceil>(used <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used)\<rceil>\<^sub>p
  &&  ((groups + (i * sizeof(INT))) # INT |-> (Znth i groups_data 0))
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
  \<lceil>(\<forall> k_id449::int. (((0 <= k_id449) & (k_id449 < (Zlength groups_data))) \<longrightarrow> ((1 <= (Znth k_id449 groups_data 0)) & ((Znth k_id449 groups_data 0) <= capacity))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength groups_data))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= buses)\<rceil>\<^sub>p &&
  \<lceil>(buses <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= used)\<rceil>\<^sub>p &&
  \<lceil>(used <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(GreedyPrefixState (sublist (0::int) i groups_data :: (int list)) capacity buses used)\<rceil>\<^sub>p
  &&  ((groups + (i * sizeof(INT))) # INT |-> (Znth i groups_data 0))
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
