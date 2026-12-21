theory house_robber_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "house_robber_lib"
begin

named_theorems house_robber_goal_vc_proofs "Primary VC proofs"

locale house_robber_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

abbreviation rob_safety_wit_1 :: "bool" where
  "rob_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''prev2'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full nums n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation rob_safety_wit_2 :: "bool" where
  "rob_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''prev1'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''prev2'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full nums n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation rob_safety_wit_3 :: "bool" where
  "rob_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''prev1'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''prev2'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full nums n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation rob_safety_wit_4 :: "bool" where
  "rob_safety_wit_4 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (n::int) (i::int) (prev1::int) (prev2::int).
      ((i < n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      ((  (IntArray.full nums n l)
  ** ((cenv_variable_address qcp_selected_env ''take'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''prev1'') # INT |-> prev1)
  ** ((cenv_variable_address qcp_selected_env ''prev2'') # INT |-> prev2)) |-- (  \<lceil>((prev2 + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (prev2 + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (nums::int) (n::int) (i::int) (prev1::int) (prev2::int).
      ((i < n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      ((  (IntArray.full nums n l)
  ** ((cenv_variable_address qcp_selected_env ''take'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''prev1'') # INT |-> prev1)
  ** ((cenv_variable_address qcp_selected_env ''prev2'') # INT |-> prev2)) |-- (  \<lceil>((prev2 + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (prev2 + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation rob_safety_wit_4_split_goal_1 :: "bool" where
  "rob_safety_wit_4_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (n::int) (i::int) (prev1::int) (prev2::int).
      ((i < n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      ((  (IntArray.full nums n l)
  ** ((cenv_variable_address qcp_selected_env ''take'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''prev1'') # INT |-> prev1)
  ** ((cenv_variable_address qcp_selected_env ''prev2'') # INT |-> prev2)) |-- (  \<lceil>((prev2 + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation rob_safety_wit_4_split_goal_2 :: "bool" where
  "rob_safety_wit_4_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (n::int) (i::int) (prev1::int) (prev2::int).
      ((i < n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      ((  (IntArray.full nums n l)
  ** ((cenv_variable_address qcp_selected_env ''take'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''prev1'') # INT |-> prev1)
  ** ((cenv_variable_address qcp_selected_env ''prev2'') # INT |-> prev2)) |-- (  \<lceil>((INT_MIN) <= (prev2 + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation rob_safety_wit_5 :: "bool" where
  "rob_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (n::int) (i::int) (prev1::int) (prev2::int).
      (((prev2 + (Znth i l 0)) > prev1) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      ((  (IntArray.full nums n l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''prev1'') # INT |-> (prev2 + (Znth i l 0)))
  ** ((cenv_variable_address qcp_selected_env ''prev2'') # INT |-> prev1)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation rob_safety_wit_6 :: "bool" where
  "rob_safety_wit_6 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (n::int) (i::int) (prev1::int) (prev2::int).
      (((prev2 + (Znth i l 0)) > prev1) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      ((  (IntArray.full nums n l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''prev1'') # INT |-> (prev2 + (Znth i l 0)))
  ** ((cenv_variable_address qcp_selected_env ''prev2'') # INT |-> prev1)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation rob_safety_wit_7 :: "bool" where
  "rob_safety_wit_7 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (n::int) (i::int) (prev1::int) (prev2::int).
      (((prev2 + (Znth i l 0)) <= prev1) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      ((  (IntArray.full nums n l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''prev1'') # INT |-> prev1)
  ** ((cenv_variable_address qcp_selected_env ''prev2'') # INT |-> prev1)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation rob_safety_wit_8 :: "bool" where
  "rob_safety_wit_8 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (n::int) (i::int) (prev1::int) (prev2::int).
      (((prev2 + (Znth i l 0)) <= prev1) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      ((  (IntArray.full nums n l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''prev1'') # INT |-> prev1)
  ** ((cenv_variable_address qcp_selected_env ''prev2'') # INT |-> prev1)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation rob_entail_wit_1 :: "bool" where
  "rob_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums n l)) |-- (  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = n)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(HouseRobberDPState l (0::int) (0::int) (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full nums n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(HouseRobberDPState l (0::int) (0::int) (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation rob_entail_wit_1_split_goal_1 :: "bool" where
  "rob_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (HouseRobberDPState l (0::int) (0::int) (0::int))))"

abbreviation rob_entail_wit_2_1 :: "bool" where
  "rob_entail_wit_2_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (n::int) (i::int) (prev1::int) (prev2::int).
      (((prev2 + (Znth i l 0)) > prev1) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      ((  (IntArray.full nums n l)) |-- (  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = n)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(HouseRobberDPState l (i + 1) prev1 (prev2 + (Znth i l 0)))\<rceil>\<^sub>p
  &&  (IntArray.full nums n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (prev1::int) (prev2::int).
      (((prev2 + (Znth i l 0)) > prev1) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(HouseRobberDPState l (i + 1) prev1 (prev2 + (Znth i l 0)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation rob_entail_wit_2_1_split_goal_1 :: "bool" where
  "rob_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (prev1::int) (prev2::int).
      (((prev2 + (Znth i l 0)) > prev1) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      (HouseRobberDPState l (i + 1) prev1 (prev2 + (Znth i l 0)))))"

abbreviation rob_entail_wit_2_2 :: "bool" where
  "rob_entail_wit_2_2 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (n::int) (i::int) (prev1::int) (prev2::int).
      (((prev2 + (Znth i l 0)) <= prev1) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      ((  (IntArray.full nums n l)) |-- (  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = n)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(HouseRobberDPState l (i + 1) prev1 prev1)\<rceil>\<^sub>p
  &&  (IntArray.full nums n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (prev1::int) (prev2::int).
      (((prev2 + (Znth i l 0)) <= prev1) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(HouseRobberDPState l (i + 1) prev1 prev1)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation rob_entail_wit_2_2_split_goal_1 :: "bool" where
  "rob_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (prev1::int) (prev2::int).
      (((prev2 + (Znth i l 0)) <= prev1) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      (HouseRobberDPState l (i + 1) prev1 prev1)))"

abbreviation rob_return_wit_1 :: "bool" where
  "rob_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (n::int) (i::int) (prev1::int) (prev2::int).
      ((i >= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      ((  (IntArray.full nums n l)) |-- (  \<lceil>(HouseRobberAnswer l prev1)\<rceil>\<^sub>p
  &&  (IntArray.full nums n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (prev1::int) (prev2::int).
      ((i >= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(HouseRobberAnswer l prev1)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation rob_return_wit_1_split_goal_1 :: "bool" where
  "rob_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (prev1::int) (prev2::int).
      ((i >= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      (HouseRobberAnswer l prev1)))"

abbreviation rob_partial_solve_wit_1 :: "bool" where
  "rob_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (n::int) (i::int) (prev1::int) (prev2::int).
      ((i < n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (HouseRobberDPState l i prev2 prev1) \<longrightarrow>
      ((  (IntArray.full nums n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = n)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(HouseRobberDPState l i prev2 prev1)\<rceil>\<^sub>p
  &&  ((nums + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i nums i (0::int) n l)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "HouseRobberAnswer", "HouseRobberDPState", "IntArray.full", "(>=)", "(<=)", "List.list_all", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + house_robber_goal_Operations 
+
  assumes proof_of_rob_safety_wit_1: "rob_safety_wit_1"
  and proof_of_rob_safety_wit_2: "rob_safety_wit_2"
  and proof_of_rob_safety_wit_3: "rob_safety_wit_3"
  and proof_of_rob_safety_wit_4: "rob_safety_wit_4"
  and proof_of_rob_safety_wit_5: "rob_safety_wit_5"
  and proof_of_rob_safety_wit_6: "rob_safety_wit_6"
  and proof_of_rob_safety_wit_7: "rob_safety_wit_7"
  and proof_of_rob_safety_wit_8: "rob_safety_wit_8"
  and proof_of_rob_entail_wit_1: "rob_entail_wit_1"
  and proof_of_rob_entail_wit_2_1: "rob_entail_wit_2_1"
  and proof_of_rob_entail_wit_2_2: "rob_entail_wit_2_2"
  and proof_of_rob_return_wit_1: "rob_return_wit_1"
  and proof_of_rob_partial_solve_wit_1: "rob_partial_solve_wit_1"

end
