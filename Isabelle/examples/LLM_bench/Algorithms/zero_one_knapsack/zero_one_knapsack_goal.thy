theory zero_one_knapsack_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "zero_one_knapsack_lib"
begin

named_theorems zero_one_knapsack_goal_vc_proofs "Primary VC proofs"

locale zero_one_knapsack_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

abbreviation zeroOneKnapsack_safety_wit_1 :: "bool" where
  "zeroOneKnapsack_safety_wit_1 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int).
      ((0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      ((Zlength weights_l) = n) \<longrightarrow>
      ((Zlength values_l) = n) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((>=) (capacity + 1) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''width'') # INT |->_)
  ** (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (90601::int))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)) |-- (  \<lceil>((capacity + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (capacity + 1))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_2 :: "bool" where
  "zeroOneKnapsack_safety_wit_2 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int).
      ((0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      ((Zlength weights_l) = n) \<longrightarrow>
      ((Zlength values_l) = n) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((>=) (capacity + 1) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''width'') # INT |->_)
  ** (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (90601::int))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_3 :: "bool" where
  "zeroOneKnapsack_safety_wit_3 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int).
      ((0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      ((Zlength weights_l) = n) \<longrightarrow>
      ((Zlength values_l) = n) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((>=) (capacity + 1) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> (capacity + 1))
  ** (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (90601::int))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_4 :: "bool" where
  "zeroOneKnapsack_safety_wit_4 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int).
      ((i <= n) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowsDone weights_l values_l capacity dp_l i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i * width) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i * width) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_5 :: "bool" where
  "zeroOneKnapsack_safety_wit_5 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''idx'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(((i * width) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i * width) + j))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_6 :: "bool" where
  "zeroOneKnapsack_safety_wit_6 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''idx'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((i * width) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * width))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_7 :: "bool" where
  "zeroOneKnapsack_safety_wit_7 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_8 :: "bool" where
  "zeroOneKnapsack_safety_wit_8 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((i = 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_9 :: "bool" where
  "zeroOneKnapsack_safety_wit_9 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_10 :: "bool" where
  "zeroOneKnapsack_safety_wit_10 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j = 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_11 :: "bool" where
  "zeroOneKnapsack_safety_wit_11 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''item'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i - 1))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_12 :: "bool" where
  "zeroOneKnapsack_safety_wit_12 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''item'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_13 :: "bool" where
  "zeroOneKnapsack_safety_wit_13 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''without'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((((i - 1) * width) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((i - 1) * width) + j))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_14 :: "bool" where
  "zeroOneKnapsack_safety_wit_14 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''without'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(((i - 1) * width) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i - 1) * width))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_15 :: "bool" where
  "zeroOneKnapsack_safety_wit_15 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''without'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i - 1))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_16 :: "bool" where
  "zeroOneKnapsack_safety_wit_16 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''without'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_17 :: "bool" where
  "zeroOneKnapsack_safety_wit_17 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''prev'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''without'') # INT |-> (Znth ((((i - 1) * width) + j) - 0) dp_l 0))
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_18 :: "bool" where
  "zeroOneKnapsack_safety_wit_18 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''prev'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''without'') # INT |-> (Znth ((((i - 1) * width) + j) - 0) dp_l 0))
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((j - (Znth (i - 1) weights_l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j - (Znth (i - 1) weights_l 0)))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_19 :: "bool" where
  "zeroOneKnapsack_safety_wit_19 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''prev'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''without'') # INT |-> (Znth ((((i - 1) * width) + j) - 0) dp_l 0))
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(((i - 1) * width) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i - 1) * width))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_20 :: "bool" where
  "zeroOneKnapsack_safety_wit_20 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''prev'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''without'') # INT |-> (Znth ((((i - 1) * width) + j) - 0) dp_l 0))
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i - 1))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_21 :: "bool" where
  "zeroOneKnapsack_safety_wit_21 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''prev'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''without'') # INT |-> (Znth ((((i - 1) * width) + j) - 0) dp_l 0))
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_22 :: "bool" where
  "zeroOneKnapsack_safety_wit_22 \<equiv>
    (
(\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''with_val'') # INT |->_)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''prev'') # INT |-> (Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** ((cenv_variable_address qcp_selected_env ''without'') # INT |-> (Znth ((((i - 1) * width) + j) - 0) dp_l 0))
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''with_val'') # INT |->_)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''prev'') # INT |-> (Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** ((cenv_variable_address qcp_selected_env ''without'') # INT |-> (Znth ((((i - 1) * width) + j) - 0) dp_l 0))
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)))\<rceil>\<^sub>p)))))"

abbreviation zeroOneKnapsack_safety_wit_22_split_goal_1 :: "bool" where
  "zeroOneKnapsack_safety_wit_22_split_goal_1 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''with_val'') # INT |->_)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''prev'') # INT |-> (Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** ((cenv_variable_address qcp_selected_env ''without'') # INT |-> (Znth ((((i - 1) * width) + j) - 0) dp_l 0))
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_22_split_goal_2 :: "bool" where
  "zeroOneKnapsack_safety_wit_22_split_goal_2 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''with_val'') # INT |->_)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''prev'') # INT |-> (Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** ((cenv_variable_address qcp_selected_env ''without'') # INT |-> (Znth ((((i - 1) * width) + j) - 0) dp_l 0))
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((INT_MIN) <= ((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_23 :: "bool" where
  "zeroOneKnapsack_safety_wit_23 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((i = 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((0::int) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_24 :: "bool" where
  "zeroOneKnapsack_safety_wit_24 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((i = 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((0::int) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_25 :: "bool" where
  "zeroOneKnapsack_safety_wit_25 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j = 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((0::int) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_26 :: "bool" where
  "zeroOneKnapsack_safety_wit_26 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j = 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((0::int) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_27 :: "bool" where
  "zeroOneKnapsack_safety_wit_27 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) > (Znth ((((i - 1) * width) + j) - 0) dp_l 0)) \<longrightarrow>
      (0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_28 :: "bool" where
  "zeroOneKnapsack_safety_wit_28 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) > (Znth ((((i - 1) * width) + j) - 0) dp_l 0)) \<longrightarrow>
      (0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_29 :: "bool" where
  "zeroOneKnapsack_safety_wit_29 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) <= (Znth ((((i - 1) * width) + j) - 0) dp_l 0)) \<longrightarrow>
      (0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_30 :: "bool" where
  "zeroOneKnapsack_safety_wit_30 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) <= (Znth ((((i - 1) * width) + j) - 0) dp_l 0)) \<longrightarrow>
      (0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_31 :: "bool" where
  "zeroOneKnapsack_safety_wit_31 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      (((Znth (i - 1) weights_l 0) > j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_32 :: "bool" where
  "zeroOneKnapsack_safety_wit_32 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      (((Znth (i - 1) weights_l 0) > j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_33 :: "bool" where
  "zeroOneKnapsack_safety_wit_33 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j > capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_34 :: "bool" where
  "zeroOneKnapsack_safety_wit_34 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j > capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_35 :: "bool" where
  "zeroOneKnapsack_safety_wit_35 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int).
      ((width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l 0)) \<longrightarrow>
      (0 <= ((n * width) + capacity)) \<longrightarrow>
      (((n * width) + capacity) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''result'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(((n * width) + capacity) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((n * width) + capacity))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_safety_wit_36 :: "bool" where
  "zeroOneKnapsack_safety_wit_36 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int).
      ((width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l 0)) \<longrightarrow>
      (0 <= ((n * width) + capacity)) \<longrightarrow>
      (((n * width) + capacity) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''result'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((n * width) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (n * width))\<rceil>\<^sub>p))))"

abbreviation zeroOneKnapsack_entail_wit_1 :: "bool" where
  "zeroOneKnapsack_entail_wit_1 \<equiv>
    (
(\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int).
      ((0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      ((Zlength weights_l) = n) \<longrightarrow>
      ((Zlength values_l) = n) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((>=) (capacity + 1) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      ((  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (90601::int))
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)) |-- (  EX dp_l::(int list).
  \<lceil>((capacity + 1) = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowsDone weights_l values_l capacity dp_l (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (0 * (capacity + 1)) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (0 * (capacity + 1)) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))) \<or>
(
(\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int).
      ((0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      ((Zlength weights_l) = n) \<longrightarrow>
      ((Zlength values_l) = n) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((>=) (capacity + 1) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      ((  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (90601::int))) |-- (  EX dp_l::(int list).
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowsDone weights_l values_l capacity dp_l (0::int))\<rceil>\<^sub>p
  &&  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (0 * (capacity + 1)) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (0 * (capacity + 1)) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int)))))))"

abbreviation zeroOneKnapsack_entail_wit_2 :: "bool" where
  "zeroOneKnapsack_entail_wit_2 \<equiv>
    (
(\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int).
      ((i <= n) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowsDone weights_l values_l capacity dp_l i) \<longrightarrow>
      ((  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i * width) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i * width) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l_2 i (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + 0) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + 0) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))) \<or>
(
(\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int).
      ((i <= n) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowsDone weights_l values_l capacity dp_l i) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i * width) dp_l)) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l_2 i (0::int))\<rceil>\<^sub>p
  &&  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + 0) dp_l_2))))))"

abbreviation zeroOneKnapsack_entail_wit_3 :: "bool" where
  "zeroOneKnapsack_entail_wit_3 \<equiv>
    (
(\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(0 <= ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p &&
  \<lceil>(j <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(width <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(j >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(width >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(capacity >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l i j)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))) \<or>
(
(\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((i * (capacity + 1)) + j) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation zeroOneKnapsack_entail_wit_3_split_goal_1 :: "bool" where
  "zeroOneKnapsack_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      (((i * (capacity + 1)) + j) < ((n + 1) * (capacity + 1)))))"

abbreviation zeroOneKnapsack_entail_wit_4 :: "bool" where
  "zeroOneKnapsack_entail_wit_4 \<equiv>
    (
(\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(0 <= (((i - 1) * width) + j))\<rceil>\<^sub>p &&
  \<lceil>((((i - 1) * width) + j) < ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) values_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((i - 1) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) values_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p &&
  \<lceil>(j <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(width <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(j >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(width >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(capacity >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l i j)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))) \<or>
(
(\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((((i - 1) * (capacity + 1)) + j) < ((i * (capacity + 1)) + j))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation zeroOneKnapsack_entail_wit_4_split_goal_1 :: "bool" where
  "zeroOneKnapsack_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((((i - 1) * (capacity + 1)) + j) < ((i * (capacity + 1)) + j))))"

abbreviation zeroOneKnapsack_entail_wit_5 :: "bool" where
  "zeroOneKnapsack_entail_wit_5 \<equiv>
    (
(\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      (((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''without'') # INT |-> (Znth ((((i - 1) * width) + j) - 0) dp_l 0))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))))\<rceil>\<^sub>p &&
  \<lceil>((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) <= j)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((i - 1) * width) + j))\<rceil>\<^sub>p &&
  \<lceil>((((i - 1) * width) + j) < ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) values_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((i - 1) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) values_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p &&
  \<lceil>(j <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(width <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(j >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(width >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(capacity >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l i j)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''w'') # INT |-> (Znth (i - 1) weights_l 0))
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''without'') # INT |-> (Znth ((((i - 1) * width) + j) - 0) dp_l 0))
  ** (IntArray.full values n values_l)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.full weights n weights_l)
  ** ((cenv_variable_address qcp_selected_env ''item'') # INT |-> (i - 1))
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> ((i * width) + j))
  ** ((cenv_variable_address qcp_selected_env ''weights'') # PTR |-> weights)
  ** ((cenv_variable_address qcp_selected_env ''values'') # PTR |-> values)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''capacity'') # INT |-> capacity)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))) \<or>
(
(\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      (((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((((i - 1) * (capacity + 1)) + (j - (Znth (i - 1) weights_l 0))) < ((i * (capacity + 1)) + j))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation zeroOneKnapsack_entail_wit_5_split_goal_1 :: "bool" where
  "zeroOneKnapsack_entail_wit_5_split_goal_1 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      (((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((((i - 1) * (capacity + 1)) + (j - (Znth (i - 1) weights_l 0))) < ((i * (capacity + 1)) + j))))"

abbreviation zeroOneKnapsack_entail_wit_6_1 :: "bool" where
  "zeroOneKnapsack_entail_wit_6_1 \<equiv>
    (
(\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((i = 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((0::int) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1))\<rceil>\<^sub>p
  &&  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + (j + 1)) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + (j + 1)) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))) \<or>
(
(\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((i = 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((0::int) # ([] :: int list))))) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1))\<rceil>\<^sub>p
  &&  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + (j + 1)) dp_l_2))))))"

abbreviation zeroOneKnapsack_entail_wit_6_2 :: "bool" where
  "zeroOneKnapsack_entail_wit_6_2 \<equiv>
    (
(\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j = 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((0::int) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1))\<rceil>\<^sub>p
  &&  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + (j + 1)) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + (j + 1)) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))) \<or>
(
(\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j = 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((0::int) # ([] :: int list))))) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1))\<rceil>\<^sub>p
  &&  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + (j + 1)) dp_l_2))))))"

abbreviation zeroOneKnapsack_entail_wit_6_3 :: "bool" where
  "zeroOneKnapsack_entail_wit_6_3 \<equiv>
    (
(\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) > (Znth ((((i - 1) * width) + j) - 0) dp_l 0)) \<longrightarrow>
      (0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1))\<rceil>\<^sub>p
  &&  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + (j + 1)) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + (j + 1)) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))) \<or>
(
(\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) > (Znth ((((i - 1) * width) + j) - 0) dp_l 0)) \<longrightarrow>
      (0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ (((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) # ([] :: int list))))) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1))\<rceil>\<^sub>p
  &&  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + (j + 1)) dp_l_2))))))"

abbreviation zeroOneKnapsack_entail_wit_6_4 :: "bool" where
  "zeroOneKnapsack_entail_wit_6_4 \<equiv>
    (
(\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) <= (Znth ((((i - 1) * width) + j) - 0) dp_l 0)) \<longrightarrow>
      (0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1))\<rceil>\<^sub>p
  &&  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + (j + 1)) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + (j + 1)) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))) \<or>
(
(\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) <= (Znth ((((i - 1) * width) + j) - 0) dp_l 0)) \<longrightarrow>
      (0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) # ([] :: int list))))) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1))\<rceil>\<^sub>p
  &&  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + (j + 1)) dp_l_2))))))"

abbreviation zeroOneKnapsack_entail_wit_6_5 :: "bool" where
  "zeroOneKnapsack_entail_wit_6_5 \<equiv>
    (
(\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      (((Znth (i - 1) weights_l 0) > j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1))\<rceil>\<^sub>p
  &&  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + (j + 1)) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + (j + 1)) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))) \<or>
(
(\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      (((Znth (i - 1) weights_l 0) > j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (((i * width) + j) + 1) (dp_l @ ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) # ([] :: int list))))) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l_2 i (j + 1))\<rceil>\<^sub>p
  &&  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + (j + 1)) dp_l_2))))))"

abbreviation zeroOneKnapsack_entail_wit_7 :: "bool" where
  "zeroOneKnapsack_entail_wit_7 \<equiv>
    (
(\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j > capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowsDone weights_l values_l capacity dp_l_2 (i + 1))\<rceil>\<^sub>p
  &&  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i + 1) * width) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i + 1) * width) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))) \<or>
(
(\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j > capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l_2)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowsDone weights_l values_l capacity dp_l_2 (i + 1))\<rceil>\<^sub>p
  &&  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i + 1) * width) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i + 1) * width) ((n + 1) * (capacity + 1))))))))"

abbreviation zeroOneKnapsack_entail_wit_8 :: "bool" where
  "zeroOneKnapsack_entail_wit_8 \<equiv>
    (
(\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int).
      ((i > n) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowsDone weights_l values_l capacity dp_l i) \<longrightarrow>
      ((  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i * width) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i * width) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l_2 0))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((n * width) + capacity))\<rceil>\<^sub>p &&
  \<lceil>(((n * width) + capacity) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p
  &&  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))) \<or>
(
(\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int).
      ((i > n) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowsDone weights_l values_l capacity dp_l i) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i * width) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i * width) ((n + 1) * (capacity + 1)))) |-- (  EX dp_l_2::(int list).
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l_2 0))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((n * width) + capacity))\<rceil>\<^sub>p &&
  \<lceil>(((n * width) + capacity) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p
  &&  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) dp_l_2))))))"

abbreviation zeroOneKnapsack_entail_wit_9 :: "bool" where
  "zeroOneKnapsack_entail_wit_9 \<equiv>
    (
(\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int).
      ((width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l 0)) \<longrightarrow>
      (0 <= ((n * width) + capacity)) \<longrightarrow>
      (((n * width) + capacity) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |-> width)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l 0))\<rceil>\<^sub>p
  &&  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (90601::int))
  ** ((cenv_variable_address qcp_selected_env ''width'') # INT |->_)))))) \<or>
(
(\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int).
      ((width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l 0)) \<longrightarrow>
      (0 <= ((n * width) + capacity)) \<longrightarrow>
      (((n * width) + capacity) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (90601::int)))))))"

abbreviation zeroOneKnapsack_entail_wit_9_split_goal_spatial :: "bool" where
  "zeroOneKnapsack_entail_wit_9_split_goal_spatial \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (n::int) (capacity::int) (dp_l::(int list)) (width::int).
      ((width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l 0)) \<longrightarrow>
      (0 <= ((n * width) + capacity)) \<longrightarrow>
      (((n * width) + capacity) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (90601::int))))))"

abbreviation zeroOneKnapsack_return_wit_1 :: "bool" where
  "zeroOneKnapsack_return_wit_1 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (result::int).
      ((KnapsackMaxValue weights_l values_l n capacity result) \<longrightarrow>
      ((  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)) |-- (  \<lceil>(KnapsackMaxValue weights_l values_l n capacity result)\<rceil>\<^sub>p
  &&  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)))))"

abbreviation zeroOneKnapsack_partial_solve_wit_1 :: "bool" where
  "zeroOneKnapsack_partial_solve_wit_1 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((i = 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(i = 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p &&
  \<lceil>(j <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(width <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(j >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(width >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(capacity >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l i j)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (((i * width) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))"

abbreviation zeroOneKnapsack_partial_solve_wit_2 :: "bool" where
  "zeroOneKnapsack_partial_solve_wit_2 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j = 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(j = 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p &&
  \<lceil>(j <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(width <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(j >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(width >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(capacity >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l i j)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (((i * width) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))"

abbreviation zeroOneKnapsack_partial_solve_wit_3 :: "bool" where
  "zeroOneKnapsack_partial_solve_wit_3 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p &&
  \<lceil>(j <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(width <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(j >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(width >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(capacity >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l i j)\<rceil>\<^sub>p
  &&  ((weights + ((i - 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (i - 1) weights_l 0))
  ** (IntArray.missing_i weights (i - 1) (0::int) n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))"

abbreviation zeroOneKnapsack_partial_solve_wit_4 :: "bool" where
  "zeroOneKnapsack_partial_solve_wit_4 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p &&
  \<lceil>(j <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(width <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(j >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(width >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(capacity >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l i j)\<rceil>\<^sub>p
  &&  ((values + ((i - 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (i - 1) values_l 0))
  ** (IntArray.missing_i values (i - 1) (0::int) n values_l)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))"

abbreviation zeroOneKnapsack_partial_solve_wit_5 :: "bool" where
  "zeroOneKnapsack_partial_solve_wit_5 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(0 <= (((i - 1) * width) + j))\<rceil>\<^sub>p &&
  \<lceil>((((i - 1) * width) + j) < ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) values_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((i - 1) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) values_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p &&
  \<lceil>(j <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(width <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(j >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(width >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(capacity >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l i j)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + ((((i - 1) * width) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth ((((i - 1) * width) + j) - 0) dp_l 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''dp'') (((i - 1) * width) + j) (0::int) ((i * width) + j) dp_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))"

abbreviation zeroOneKnapsack_partial_solve_wit_6 :: "bool" where
  "zeroOneKnapsack_partial_solve_wit_6 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))))\<rceil>\<^sub>p &&
  \<lceil>((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) <= j)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((i - 1) * width) + j))\<rceil>\<^sub>p &&
  \<lceil>((((i - 1) * width) + j) < ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) values_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((i - 1) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) values_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p &&
  \<lceil>(j <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(width <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(j >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(width >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(capacity >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l i j)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''dp'') (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) (0::int) ((i * width) + j) dp_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))"

abbreviation zeroOneKnapsack_partial_solve_wit_7 :: "bool" where
  "zeroOneKnapsack_partial_solve_wit_7 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) > (Znth ((((i - 1) * width) + j) - 0) dp_l 0)) \<longrightarrow>
      (0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) > (Znth ((((i - 1) * width) + j) - 0) dp_l 0))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))))\<rceil>\<^sub>p &&
  \<lceil>((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) <= j)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((i - 1) * width) + j))\<rceil>\<^sub>p &&
  \<lceil>((((i - 1) * width) + j) < ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) values_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((i - 1) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) values_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p &&
  \<lceil>(j <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(width <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(j >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(width >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(capacity >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l i j)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (((i * width) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))"

abbreviation zeroOneKnapsack_partial_solve_wit_8 :: "bool" where
  "zeroOneKnapsack_partial_solve_wit_8 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      ((((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) <= (Znth ((((i - 1) * width) + j) - 0) dp_l 0)) \<longrightarrow>
      (0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0)))) \<longrightarrow>
      ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j)) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(((Znth ((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) - 0) dp_l 0) + (Znth (i - 1) values_l 0)) <= (Znth ((((i - 1) * width) + j) - 0) dp_l 0))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))))\<rceil>\<^sub>p &&
  \<lceil>((((i - 1) * width) + (j - (Znth (i - 1) weights_l 0))) < ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((((i - 1) * width) + j) - 0) dp_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth ((((i - 1) * width) + j) - 0) dp_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) <= j)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((i - 1) * width) + j))\<rceil>\<^sub>p &&
  \<lceil>((((i - 1) * width) + j) < ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) values_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((i - 1) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) values_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p &&
  \<lceil>(j <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(width <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(j >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(width >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(capacity >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l i j)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (((i * width) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))"

abbreviation zeroOneKnapsack_partial_solve_wit_9 :: "bool" where
  "zeroOneKnapsack_partial_solve_wit_9 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int) (i::int) (j::int).
      (((Znth (i - 1) weights_l 0) > j) \<longrightarrow>
      (0 <= (((i - 1) * width) + j)) \<longrightarrow>
      ((((i - 1) * width) + j) < ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) <= INT_MAX) \<longrightarrow>
      ((i - 1) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) <= INT_MAX) \<longrightarrow>
      ((Znth (i - 1) values_l 0) <= INT_MAX) \<longrightarrow>
      (((i * width) + j) >= INT_MIN) \<longrightarrow>
      ((i - 1) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) weights_l 0) >= INT_MIN) \<longrightarrow>
      ((Znth (i - 1) values_l 0) >= INT_MIN) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (0 <= ((i * width) + j)) \<longrightarrow>
      (((i * width) + j) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      (j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (width <= INT_MAX) \<longrightarrow>
      (capacity <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (width >= INT_MIN) \<longrightarrow>
      (capacity >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (j <= capacity) \<longrightarrow>
      (width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (capacity + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) weights_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) values_l) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) dp_l) \<longrightarrow>
      (Forall ((>=) (4000000::int) :: (int => bool)) dp_l) \<longrightarrow>
      (KnapsackRowProgress weights_l values_l capacity dp_l i j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((i * width) + j) ((n + 1) * (capacity + 1)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>((Znth (i - 1) weights_l 0) > j)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((i - 1) * width) + j))\<rceil>\<^sub>p &&
  \<lceil>((((i - 1) * width) + j) < ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) values_l 0) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((i - 1) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) weights_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) values_l 0) >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * width) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * width) + j) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p &&
  \<lceil>(j <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(width <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(j >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(width >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(capacity >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(n >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) weights_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) values_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (4000000::int) :: (int => bool)) dp_l)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackRowProgress weights_l values_l capacity dp_l i j)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (((i * width) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (((i * width) + j) + 1) ((n + 1) * (capacity + 1)))
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) ((i * width) + j) dp_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))"

abbreviation zeroOneKnapsack_partial_solve_wit_10 :: "bool" where
  "zeroOneKnapsack_partial_solve_wit_10 \<equiv>
    (\<forall> (weights_l::(int list)) (values_l::(int list)) (weights::int) (values::int) (n::int) (capacity::int) (dp_l::(int list)) (width::int).
      ((width = (capacity + 1)) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 300) \<longrightarrow>
      (0 <= capacity) \<longrightarrow>
      (capacity <= 300) \<longrightarrow>
      (KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l 0)) \<longrightarrow>
      (0 <= ((n * width) + capacity)) \<longrightarrow>
      (((n * width) + capacity) < ((n + 1) * (capacity + 1))) \<longrightarrow>
      ((  (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))) |-- (  \<lceil>(width = (capacity + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300)\<rceil>\<^sub>p &&
  \<lceil>(0 <= capacity)\<rceil>\<^sub>p &&
  \<lceil>(capacity <= 300)\<rceil>\<^sub>p &&
  \<lceil>(KnapsackMaxValue weights_l values_l n capacity (Znth ((n * width) + capacity) dp_l 0))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((n * width) + capacity))\<rceil>\<^sub>p &&
  \<lceil>(((n * width) + capacity) < ((n + 1) * (capacity + 1)))\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (((n * width) + capacity) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth ((n * width) + capacity) dp_l 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''dp'') ((n * width) + capacity) (0::int) ((n + 1) * (capacity + 1)) dp_l)
  ** (IntArray.full weights n weights_l)
  ** (IntArray.full values n values_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') ((n + 1) * (capacity + 1)) (90601::int))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "KnapsackMaxValue", "INT_MIN", "INT_MAX", "KnapsackRowProgress", "IntArray.undef_seg", "IntArray.seg", "KnapsackRowsDone", "IntArray.full", "IntArray.undef_full", "(>=)", "(<=)", "List.list_all", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + zero_one_knapsack_goal_Operations 
+
  assumes proof_of_zeroOneKnapsack_safety_wit_1: "zeroOneKnapsack_safety_wit_1"
  and proof_of_zeroOneKnapsack_safety_wit_2: "zeroOneKnapsack_safety_wit_2"
  and proof_of_zeroOneKnapsack_safety_wit_3: "zeroOneKnapsack_safety_wit_3"
  and proof_of_zeroOneKnapsack_safety_wit_4: "zeroOneKnapsack_safety_wit_4"
  and proof_of_zeroOneKnapsack_safety_wit_5: "zeroOneKnapsack_safety_wit_5"
  and proof_of_zeroOneKnapsack_safety_wit_6: "zeroOneKnapsack_safety_wit_6"
  and proof_of_zeroOneKnapsack_safety_wit_7: "zeroOneKnapsack_safety_wit_7"
  and proof_of_zeroOneKnapsack_safety_wit_8: "zeroOneKnapsack_safety_wit_8"
  and proof_of_zeroOneKnapsack_safety_wit_9: "zeroOneKnapsack_safety_wit_9"
  and proof_of_zeroOneKnapsack_safety_wit_10: "zeroOneKnapsack_safety_wit_10"
  and proof_of_zeroOneKnapsack_safety_wit_11: "zeroOneKnapsack_safety_wit_11"
  and proof_of_zeroOneKnapsack_safety_wit_12: "zeroOneKnapsack_safety_wit_12"
  and proof_of_zeroOneKnapsack_safety_wit_13: "zeroOneKnapsack_safety_wit_13"
  and proof_of_zeroOneKnapsack_safety_wit_14: "zeroOneKnapsack_safety_wit_14"
  and proof_of_zeroOneKnapsack_safety_wit_15: "zeroOneKnapsack_safety_wit_15"
  and proof_of_zeroOneKnapsack_safety_wit_16: "zeroOneKnapsack_safety_wit_16"
  and proof_of_zeroOneKnapsack_safety_wit_17: "zeroOneKnapsack_safety_wit_17"
  and proof_of_zeroOneKnapsack_safety_wit_18: "zeroOneKnapsack_safety_wit_18"
  and proof_of_zeroOneKnapsack_safety_wit_19: "zeroOneKnapsack_safety_wit_19"
  and proof_of_zeroOneKnapsack_safety_wit_20: "zeroOneKnapsack_safety_wit_20"
  and proof_of_zeroOneKnapsack_safety_wit_21: "zeroOneKnapsack_safety_wit_21"
  and proof_of_zeroOneKnapsack_safety_wit_22: "zeroOneKnapsack_safety_wit_22"
  and proof_of_zeroOneKnapsack_safety_wit_23: "zeroOneKnapsack_safety_wit_23"
  and proof_of_zeroOneKnapsack_safety_wit_24: "zeroOneKnapsack_safety_wit_24"
  and proof_of_zeroOneKnapsack_safety_wit_25: "zeroOneKnapsack_safety_wit_25"
  and proof_of_zeroOneKnapsack_safety_wit_26: "zeroOneKnapsack_safety_wit_26"
  and proof_of_zeroOneKnapsack_safety_wit_27: "zeroOneKnapsack_safety_wit_27"
  and proof_of_zeroOneKnapsack_safety_wit_28: "zeroOneKnapsack_safety_wit_28"
  and proof_of_zeroOneKnapsack_safety_wit_29: "zeroOneKnapsack_safety_wit_29"
  and proof_of_zeroOneKnapsack_safety_wit_30: "zeroOneKnapsack_safety_wit_30"
  and proof_of_zeroOneKnapsack_safety_wit_31: "zeroOneKnapsack_safety_wit_31"
  and proof_of_zeroOneKnapsack_safety_wit_32: "zeroOneKnapsack_safety_wit_32"
  and proof_of_zeroOneKnapsack_safety_wit_33: "zeroOneKnapsack_safety_wit_33"
  and proof_of_zeroOneKnapsack_safety_wit_34: "zeroOneKnapsack_safety_wit_34"
  and proof_of_zeroOneKnapsack_safety_wit_35: "zeroOneKnapsack_safety_wit_35"
  and proof_of_zeroOneKnapsack_safety_wit_36: "zeroOneKnapsack_safety_wit_36"
  and proof_of_zeroOneKnapsack_entail_wit_1: "zeroOneKnapsack_entail_wit_1"
  and proof_of_zeroOneKnapsack_entail_wit_2: "zeroOneKnapsack_entail_wit_2"
  and proof_of_zeroOneKnapsack_entail_wit_3: "zeroOneKnapsack_entail_wit_3"
  and proof_of_zeroOneKnapsack_entail_wit_4: "zeroOneKnapsack_entail_wit_4"
  and proof_of_zeroOneKnapsack_entail_wit_5: "zeroOneKnapsack_entail_wit_5"
  and proof_of_zeroOneKnapsack_entail_wit_6_1: "zeroOneKnapsack_entail_wit_6_1"
  and proof_of_zeroOneKnapsack_entail_wit_6_2: "zeroOneKnapsack_entail_wit_6_2"
  and proof_of_zeroOneKnapsack_entail_wit_6_3: "zeroOneKnapsack_entail_wit_6_3"
  and proof_of_zeroOneKnapsack_entail_wit_6_4: "zeroOneKnapsack_entail_wit_6_4"
  and proof_of_zeroOneKnapsack_entail_wit_6_5: "zeroOneKnapsack_entail_wit_6_5"
  and proof_of_zeroOneKnapsack_entail_wit_7: "zeroOneKnapsack_entail_wit_7"
  and proof_of_zeroOneKnapsack_entail_wit_8: "zeroOneKnapsack_entail_wit_8"
  and proof_of_zeroOneKnapsack_entail_wit_9: "zeroOneKnapsack_entail_wit_9"
  and proof_of_zeroOneKnapsack_return_wit_1: "zeroOneKnapsack_return_wit_1"
  and proof_of_zeroOneKnapsack_partial_solve_wit_1: "zeroOneKnapsack_partial_solve_wit_1"
  and proof_of_zeroOneKnapsack_partial_solve_wit_2: "zeroOneKnapsack_partial_solve_wit_2"
  and proof_of_zeroOneKnapsack_partial_solve_wit_3: "zeroOneKnapsack_partial_solve_wit_3"
  and proof_of_zeroOneKnapsack_partial_solve_wit_4: "zeroOneKnapsack_partial_solve_wit_4"
  and proof_of_zeroOneKnapsack_partial_solve_wit_5: "zeroOneKnapsack_partial_solve_wit_5"
  and proof_of_zeroOneKnapsack_partial_solve_wit_6: "zeroOneKnapsack_partial_solve_wit_6"
  and proof_of_zeroOneKnapsack_partial_solve_wit_7: "zeroOneKnapsack_partial_solve_wit_7"
  and proof_of_zeroOneKnapsack_partial_solve_wit_8: "zeroOneKnapsack_partial_solve_wit_8"
  and proof_of_zeroOneKnapsack_partial_solve_wit_9: "zeroOneKnapsack_partial_solve_wit_9"
  and proof_of_zeroOneKnapsack_partial_solve_wit_10: "zeroOneKnapsack_partial_solve_wit_10"

end
