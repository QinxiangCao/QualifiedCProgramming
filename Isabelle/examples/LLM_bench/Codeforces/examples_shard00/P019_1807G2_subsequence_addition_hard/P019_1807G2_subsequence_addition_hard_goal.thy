theory P019_1807G2_subsequence_addition_hard_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P019_1807G2_subsequence_addition_hard_lib" "P019_1807G2_subsequence_addition_hard_c_program"
begin

named_theorems P019_1807G2_subsequence_addition_hard_goal_vc_proofs "Primary VC proofs"

locale P019_1807G2_subsequence_addition_hard_goal_Operations = QCP32BE_Operations  + CEnv P019_1807G2_subsequence_addition_hard_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> P019_1807G2_subsequence_addition_hard_c_program.ProgramCEnv"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)).
      (((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((1 <= (Znth i input 0)) & ((Znth i input 0) <= 200000)))) \<longrightarrow>
      ((  (IntArray.full a n sorted)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)).
      (((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((1 <= (Znth i input 0)) & ((Znth i input 0) <= 200000)))) \<longrightarrow>
      ((  (IntArray.full a n sorted)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)).
      (((Znth 0 sorted 0) ~= 1) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((1 <= (Znth i input 0)) & ((Znth i input 0) <= 200000)))) \<longrightarrow>
      ((  (IntArray.full a n sorted)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)).
      (((Znth 0 sorted 0) = 1) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((1 <= (Znth i input 0)) & ((Znth i input 0) <= 200000)))) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''sum''))
  ** (IntArray.full a n sorted)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)).
      (((Znth 0 sorted 0) = 1) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((1 <= (Znth i input 0)) & ((Znth i input 0) <= 200000)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''sum'') 1)
  ** (IntArray.full a n sorted)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)) (i::int) (sum::int).
      (((Znth i sorted 0) > sum) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k sorted 0)) & ((Znth k sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      ((  (IntArray.full a n sorted)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''sum'') sum)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)) (i::int) (sum::int).
      (((Znth i sorted 0) <= sum) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k sorted 0)) & ((Znth k sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      ((  (IntArray.full a n sorted)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''sum'') sum)) |-- (  \<lceil>((sum + (Znth i sorted 0)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (sum + (Znth i sorted 0)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)) (i::int) (sum::int).
      (((Znth i sorted 0) <= sum) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k sorted 0)) & ((Znth k sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      ((  (IntArray.full a n sorted)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''sum'') (sum + (Znth i sorted 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)) (i::int) (sum::int).
      (((Znth i sorted 0) <= sum) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k sorted 0)) & ((Znth k sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      ((  (IntArray.full a n sorted)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''sum'') (sum + (Znth i sorted 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)) (i::int) (sum::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k sorted 0)) & ((Znth k sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''sum'') sum)
  ** (IntArray.full a n sorted)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)).
      (((Znth 0 sorted 0) = 1) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((1 <= (Znth i input 0)) & ((Znth i input 0) <= 200000)))) \<longrightarrow>
      ((  (IntArray.full a n sorted)) |-- (  EX sorted_2::(int list).
  \<lceil>(n = (Zlength input))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength sorted_2) = n)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input sorted_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing sorted_2)\<rceil>\<^sub>p &&
  \<lceil>(FullDecisionSpecBridge input sorted_2)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k sorted_2 0)) & ((Znth k sorted_2 0) <= 200000))))\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= (200000 * 1))\<rceil>\<^sub>p &&
  \<lceil>(PrefixAdditionState sorted_2 (1::int) (1::int))\<rceil>\<^sub>p
  &&  (IntArray.full a n sorted_2)))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (sorted::(int list)).
      (((Znth 0 sorted 0) = 1) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 200000) \<longrightarrow>
      (\<forall> i_id509::int. (((0 <= i_id509) & (i_id509 < (Zlength input))) \<longrightarrow> ((1 <= (Znth i_id509 input 0)) & ((Znth i_id509 input 0) <= 200000)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(PrefixAdditionState sorted (1::int) (1::int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id510::int. (((0 <= k_id510) & (k_id510 < n)) \<longrightarrow> ((1 <= (Znth k_id510 sorted 0)) & ((Znth k_id510 sorted 0) <= 200000))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (sorted::(int list)).
      (((Znth 0 sorted 0) = 1) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((1 <= (Znth i input 0)) & ((Znth i input 0) <= 200000)))) \<longrightarrow>
      (PrefixAdditionState sorted (1::int) (1::int))))"

abbreviation solver_entail_wit_1_split_goal_2 :: "bool" where
  "solver_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (input::(int list)) (n::int) (sorted::(int list)).
      (((Znth 0 sorted 0) = 1) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((1 <= (Znth i input 0)) & ((Znth i input 0) <= 200000)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k sorted 0)) & ((Znth k sorted 0) <= 200000))))))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)) (i::int) (sum::int).
      (((Znth i sorted 0) <= sum) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k sorted 0)) & ((Znth k sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      ((  (IntArray.full a n sorted)) |-- (  EX sorted_2::(int list).
  \<lceil>(n = (Zlength input))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength sorted_2) = n)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input sorted_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing sorted_2)\<rceil>\<^sub>p &&
  \<lceil>(FullDecisionSpecBridge input sorted_2)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id515::int. (((0 <= k_id515) & (k_id515 < n)) \<longrightarrow> ((1 <= (Znth k_id515 sorted_2 0)) & ((Znth k_id515 sorted_2 0) <= 200000))))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (sum + (Znth i sorted 0)))\<rceil>\<^sub>p &&
  \<lceil>((sum + (Znth i sorted 0)) <= (200000 * (i + 1)))\<rceil>\<^sub>p &&
  \<lceil>(PrefixAdditionState sorted_2 (i + 1) (sum + (Znth i sorted 0)))\<rceil>\<^sub>p
  &&  (IntArray.full a n sorted_2)))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (sorted::(int list)) (i::int) (sum::int).
      (((Znth i sorted 0) <= sum) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k_id516::int. (((0 <= k_id516) & (k_id516 < n)) \<longrightarrow> ((1 <= (Znth k_id516 sorted 0)) & ((Znth k_id516 sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(PrefixAdditionState sorted (i + 1) (sum + (Znth i sorted 0)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (sorted::(int list)) (i::int) (sum::int).
      (((Znth i sorted 0) <= sum) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k sorted 0)) & ((Znth k sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      (PrefixAdditionState sorted (i + 1) (sum + (Znth i sorted 0)))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)) (i::int) (sum::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k sorted 0)) & ((Znth k sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      ((  (IntArray.full a n sorted)) |-- (  EX post::(int list).
  \<lceil>(Spec input (1::int))\<rceil>\<^sub>p
  &&  (IntArray.full a n post)))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (sorted::(int list)) (i::int) (sum::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k_id519::int. (((0 <= k_id519) & (k_id519 < n)) \<longrightarrow> ((1 <= (Znth k_id519 sorted 0)) & ((Znth k_id519 sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec input (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (sorted::(int list)) (i::int) (sum::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k sorted 0)) & ((Znth k sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      (Spec input (1::int))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)) (i::int) (sum::int).
      (((Znth i sorted 0) > sum) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k sorted 0)) & ((Znth k sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      ((  (IntArray.full a n sorted)) |-- (  EX post::(int list).
  \<lceil>(Spec input (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full a n post)))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (sorted::(int list)) (i::int) (sum::int).
      (((Znth i sorted 0) > sum) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k_id522::int. (((0 <= k_id522) & (k_id522 < n)) \<longrightarrow> ((1 <= (Znth k_id522 sorted 0)) & ((Znth k_id522 sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec input (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (sorted::(int list)) (i::int) (sum::int).
      (((Znth i sorted 0) > sum) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k sorted 0)) & ((Znth k sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      (Spec input (0::int))))"

abbreviation solver_return_wit_3 :: "bool" where
  "solver_return_wit_3 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)).
      (((Znth 0 sorted 0) ~= 1) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((1 <= (Znth i input 0)) & ((Znth i input 0) <= 200000)))) \<longrightarrow>
      ((  (IntArray.full a n sorted)) |-- (  EX post::(int list).
  \<lceil>(Spec input (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full a n post)))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (sorted::(int list)).
      (((Znth 0 sorted 0) ~= 1) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 200000) \<longrightarrow>
      (\<forall> i_id525::int. (((0 <= i_id525) & (i_id525 < (Zlength input))) \<longrightarrow> ((1 <= (Znth i_id525 input 0)) & ((Znth i_id525 input 0) <= 200000)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec input (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_3_split_goal_1 :: "bool" where
  "solver_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (sorted::(int list)).
      (((Znth 0 sorted 0) ~= 1) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((1 <= (Znth i input 0)) & ((Znth i input 0) <= 200000)))) \<longrightarrow>
      (Spec input (0::int))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int).
      ((n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((1 <= (Znth i input 0)) & ((Znth i input 0) <= 200000)))) \<longrightarrow>
      ((  (IntArray.full a n input)) |-- (  \<lceil>(n = (Zlength input))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength input))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength input))\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id528::int. (((0 <= i_id528) & (i_id528 < (Zlength input))) \<longrightarrow> ((1 <= (Znth i_id528 input 0)) & ((Znth i_id528 input 0) <= 200000))))\<rceil>\<^sub>p
  &&  (IntArray.full a n input)))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)).
      (((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((1 <= (Znth i input 0)) & ((Znth i input 0) <= 200000)))) \<longrightarrow>
      ((  (IntArray.full a n sorted)) |-- (  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input sorted)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing sorted)\<rceil>\<^sub>p &&
  \<lceil>((Zlength sorted) = n)\<rceil>\<^sub>p &&
  \<lceil>(FullDecisionSpecBridge input sorted)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength input))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength input))\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id530::int. (((0 <= i_id530) & (i_id530 < (Zlength input))) \<longrightarrow> ((1 <= (Znth i_id530 input 0)) & ((Znth i_id530 input 0) <= 200000))))\<rceil>\<^sub>p
  &&  ((a + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 0 sorted 0))
  ** (IntArray.missing_i a (0::int) (0::int) n sorted)))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)) (i::int) (sum::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k sorted 0)) & ((Znth k sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      ((  (IntArray.full a n sorted)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength input))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength sorted) = n)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input sorted)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing sorted)\<rceil>\<^sub>p &&
  \<lceil>(FullDecisionSpecBridge input sorted)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id532::int. (((0 <= k_id532) & (k_id532 < n)) \<longrightarrow> ((1 <= (Znth k_id532 sorted 0)) & ((Znth k_id532 sorted 0) <= 200000))))\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= sum)\<rceil>\<^sub>p &&
  \<lceil>(sum <= (200000 * i))\<rceil>\<^sub>p &&
  \<lceil>(PrefixAdditionState sorted i sum)\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i sorted 0))
  ** (IntArray.missing_i a i (0::int) n sorted)))))"

abbreviation solver_partial_solve_wit_4 :: "bool" where
  "solver_partial_solve_wit_4 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (sorted::(int list)) (i::int) (sum::int).
      (((Znth i sorted 0) <= sum) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength sorted) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input sorted) \<longrightarrow>
      (ListLib.increasing sorted) \<longrightarrow>
      (FullDecisionSpecBridge input sorted) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k sorted 0)) & ((Znth k sorted 0) <= 200000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (1 <= sum) \<longrightarrow>
      (sum <= (200000 * i)) \<longrightarrow>
      (PrefixAdditionState sorted i sum) \<longrightarrow>
      ((  (IntArray.full a n sorted)) |-- (  \<lceil>((Znth i sorted 0) <= sum)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength input))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength sorted) = n)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input sorted)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing sorted)\<rceil>\<^sub>p &&
  \<lceil>(FullDecisionSpecBridge input sorted)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id534::int. (((0 <= k_id534) & (k_id534 < n)) \<longrightarrow> ((1 <= (Znth k_id534 sorted 0)) & ((Znth k_id534 sorted 0) <= 200000))))\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= sum)\<rceil>\<^sub>p &&
  \<lceil>(sum <= (200000 * i))\<rceil>\<^sub>p &&
  \<lceil>(PrefixAdditionState sorted i sum)\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i sorted 0))
  ** (IntArray.missing_i a i (0::int) n sorted)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "Spec", "PrefixAdditionState", "IntArray.full", "FullDecisionSpecBridge", "Zlength", "ListLib.increasing", "(\<lambda>xs ys. mset xs = mset ys)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P019_1807G2_subsequence_addition_hard_goal_Operations 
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
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_return_wit_3: "solver_return_wit_3"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"
  and proof_of_solver_partial_solve_wit_4: "solver_partial_solve_wit_4"

end
