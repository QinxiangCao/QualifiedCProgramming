theory climbing_stairs_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "climbing_stairs_lib"
begin

named_theorems climbing_stairs_goal_vc_proofs "Primary VC proofs"

locale climbing_stairs_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation climbStairs_safety_wit_1 :: "bool" where
  "climbStairs_safety_wit_1 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''prev'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation climbStairs_safety_wit_2 :: "bool" where
  "climbStairs_safety_wit_2 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''curr'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''prev'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation climbStairs_safety_wit_3 :: "bool" where
  "climbStairs_safety_wit_3 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''curr'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''prev'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation climbStairs_safety_wit_4 :: "bool" where
  "climbStairs_safety_wit_4 \<equiv>
    (
(\<forall> (n::int) (i::int) (prev::int) (curr::int).
      ((i <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (0 <= curr) \<longrightarrow>
      (ClimbingStairsCount (i - 2) prev) \<longrightarrow>
      (ClimbingStairsCount (i - 1) curr) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''next'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''prev'') # INT |-> prev)
  ** ((cenv_variable_address qcp_selected_env ''curr'') # INT |-> curr)) |-- (  \<lceil>((prev + curr) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (prev + curr))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (n::int) (i::int) (prev::int) (curr::int).
      ((i <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (0 <= curr) \<longrightarrow>
      (ClimbingStairsCount (i - 2) prev) \<longrightarrow>
      (ClimbingStairsCount (i - 1) curr) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''next'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''prev'') # INT |-> prev)
  ** ((cenv_variable_address qcp_selected_env ''curr'') # INT |-> curr)) |-- (  \<lceil>((prev + curr) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (prev + curr))\<rceil>\<^sub>p)))))"

abbreviation climbStairs_safety_wit_4_split_goal_1 :: "bool" where
  "climbStairs_safety_wit_4_split_goal_1 \<equiv>
    (\<forall> (n::int) (i::int) (prev::int) (curr::int).
      ((i <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (0 <= curr) \<longrightarrow>
      (ClimbingStairsCount (i - 2) prev) \<longrightarrow>
      (ClimbingStairsCount (i - 1) curr) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''next'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''prev'') # INT |-> prev)
  ** ((cenv_variable_address qcp_selected_env ''curr'') # INT |-> curr)) |-- (  \<lceil>((prev + curr) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation climbStairs_safety_wit_4_split_goal_2 :: "bool" where
  "climbStairs_safety_wit_4_split_goal_2 \<equiv>
    (\<forall> (n::int) (i::int) (prev::int) (curr::int).
      ((i <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (0 <= curr) \<longrightarrow>
      (ClimbingStairsCount (i - 2) prev) \<longrightarrow>
      (ClimbingStairsCount (i - 1) curr) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''next'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''prev'') # INT |-> prev)
  ** ((cenv_variable_address qcp_selected_env ''curr'') # INT |-> curr)) |-- (  \<lceil>((INT_MIN) <= (prev + curr))\<rceil>\<^sub>p))))"

abbreviation climbStairs_safety_wit_5 :: "bool" where
  "climbStairs_safety_wit_5 \<equiv>
    (\<forall> (n::int) (i::int) (prev::int) (curr::int).
      ((i <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (0 <= curr) \<longrightarrow>
      (ClimbingStairsCount (i - 2) prev) \<longrightarrow>
      (ClimbingStairsCount (i - 1) curr) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''next'') # INT |-> (prev + curr))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''prev'') # INT |-> curr)
  ** ((cenv_variable_address qcp_selected_env ''curr'') # INT |-> (prev + curr))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation climbStairs_safety_wit_6 :: "bool" where
  "climbStairs_safety_wit_6 \<equiv>
    (\<forall> (n::int) (i::int) (prev::int) (curr::int).
      ((i <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (0 <= curr) \<longrightarrow>
      (ClimbingStairsCount (i - 2) prev) \<longrightarrow>
      (ClimbingStairsCount (i - 1) curr) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''next'') # INT |-> (prev + curr))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''prev'') # INT |-> curr)
  ** ((cenv_variable_address qcp_selected_env ''curr'') # INT |-> (prev + curr))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation climbStairs_entail_wit_1 :: "bool" where
  "climbStairs_entail_wit_1 \<equiv>
    (
(\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 45)\<rceil>\<^sub>p &&
  \<lceil>((2::int) <= 2)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(ClimbingStairsCount ((2::int) - 2) (1::int))\<rceil>\<^sub>p &&
  \<lceil>(ClimbingStairsCount ((2::int) - 1) (1::int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ClimbingStairsCount ((2::int) - 1) (1::int))\<rceil>\<^sub>p &&
  \<lceil>(ClimbingStairsCount ((2::int) - 2) (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation climbStairs_entail_wit_1_split_goal_1 :: "bool" where
  "climbStairs_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      (ClimbingStairsCount ((2::int) - 1) (1::int))))"

abbreviation climbStairs_entail_wit_1_split_goal_2 :: "bool" where
  "climbStairs_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      (ClimbingStairsCount ((2::int) - 2) (1::int))))"

abbreviation climbStairs_entail_wit_2 :: "bool" where
  "climbStairs_entail_wit_2 \<equiv>
    (
(\<forall> (n::int) (i::int) (prev::int) (curr::int).
      ((i <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (0 <= curr) \<longrightarrow>
      (ClimbingStairsCount (i - 2) prev) \<longrightarrow>
      (ClimbingStairsCount (i - 1) curr) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 45)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= curr)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (prev + curr))\<rceil>\<^sub>p &&
  \<lceil>(ClimbingStairsCount ((i + 1) - 2) curr)\<rceil>\<^sub>p &&
  \<lceil>(ClimbingStairsCount ((i + 1) - 1) (prev + curr))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (n::int) (i::int) (prev::int) (curr::int).
      ((i <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (0 <= curr) \<longrightarrow>
      (ClimbingStairsCount (i - 2) prev) \<longrightarrow>
      (ClimbingStairsCount (i - 1) curr) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ClimbingStairsCount ((i + 1) - 1) (prev + curr))\<rceil>\<^sub>p &&
  \<lceil>(ClimbingStairsCount ((i + 1) - 2) curr)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation climbStairs_entail_wit_2_split_goal_1 :: "bool" where
  "climbStairs_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (n::int) (i::int) (prev::int) (curr::int).
      ((i <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (0 <= curr) \<longrightarrow>
      (ClimbingStairsCount (i - 2) prev) \<longrightarrow>
      (ClimbingStairsCount (i - 1) curr) \<longrightarrow>
      (ClimbingStairsCount ((i + 1) - 1) (prev + curr))))"

abbreviation climbStairs_entail_wit_2_split_goal_2 :: "bool" where
  "climbStairs_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (n::int) (i::int) (prev::int) (curr::int).
      ((i <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (0 <= curr) \<longrightarrow>
      (ClimbingStairsCount (i - 2) prev) \<longrightarrow>
      (ClimbingStairsCount (i - 1) curr) \<longrightarrow>
      (ClimbingStairsCount ((i + 1) - 2) curr)))"

abbreviation climbStairs_return_wit_1 :: "bool" where
  "climbStairs_return_wit_1 \<equiv>
    (
(\<forall> (n::int) (i::int) (prev::int) (curr::int).
      ((i > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (0 <= curr) \<longrightarrow>
      (ClimbingStairsCount (i - 2) prev) \<longrightarrow>
      (ClimbingStairsCount (i - 1) curr) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ClimbingStairsCount n curr)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (n::int) (i::int) (prev::int) (curr::int).
      ((i > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (0 <= curr) \<longrightarrow>
      (ClimbingStairsCount (i - 2) prev) \<longrightarrow>
      (ClimbingStairsCount (i - 1) curr) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ClimbingStairsCount n curr)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation climbStairs_return_wit_1_split_goal_1 :: "bool" where
  "climbStairs_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (i::int) (prev::int) (curr::int).
      ((i > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 45) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (0 <= curr) \<longrightarrow>
      (ClimbingStairsCount (i - 2) prev) \<longrightarrow>
      (ClimbingStairsCount (i - 1) curr) \<longrightarrow>
      (ClimbingStairsCount n curr)))"

ML_val \<open>Printer_External_Syntax.check @{context} ["ClimbingStairsCount"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + climbing_stairs_goal_Operations 
+
  assumes proof_of_climbStairs_safety_wit_1: "climbStairs_safety_wit_1"
  and proof_of_climbStairs_safety_wit_2: "climbStairs_safety_wit_2"
  and proof_of_climbStairs_safety_wit_3: "climbStairs_safety_wit_3"
  and proof_of_climbStairs_safety_wit_4: "climbStairs_safety_wit_4"
  and proof_of_climbStairs_safety_wit_5: "climbStairs_safety_wit_5"
  and proof_of_climbStairs_safety_wit_6: "climbStairs_safety_wit_6"
  and proof_of_climbStairs_entail_wit_1: "climbStairs_entail_wit_1"
  and proof_of_climbStairs_entail_wit_2: "climbStairs_entail_wit_2"
  and proof_of_climbStairs_return_wit_1: "climbStairs_return_wit_1"

end
