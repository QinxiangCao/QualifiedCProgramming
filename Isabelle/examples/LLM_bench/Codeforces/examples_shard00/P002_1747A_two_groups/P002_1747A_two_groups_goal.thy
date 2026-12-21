theory P002_1747A_two_groups_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P002_1747A_two_groups_lib"
begin

named_theorems P002_1747A_two_groups_goal_vc_proofs "Primary VC proofs"

locale P002_1747A_two_groups_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation llabs_safety_wit_1 :: "bool" where
  "llabs_safety_wit_1 \<equiv>
    (\<forall> (x::int).
      ((x < 0) \<longrightarrow>
      ((-100000000000000) <= x) \<longrightarrow>
      (x <= 100000000000000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)) |-- (  \<lceil>(x ~= (-9223372036854775808))\<rceil>\<^sub>p))))"

abbreviation llabs_safety_wit_2 :: "bool" where
  "llabs_safety_wit_2 \<equiv>
    (\<forall> (x::int).
      (((-100000000000000) <= x) \<longrightarrow>
      (x <= 100000000000000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''x'') x)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation llabs_return_wit_1 :: "bool" where
  "llabs_return_wit_1 \<equiv>
    (
(\<forall> (x::int).
      ((x < 0) \<longrightarrow>
      ((-100000000000000) <= x) \<longrightarrow>
      (x <= 100000000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((-x) = (Zabs x))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int).
      ((x < 0) \<longrightarrow>
      ((-100000000000000) <= x) \<longrightarrow>
      (x <= 100000000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((-x) = (Zabs x))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation llabs_return_wit_1_split_goal_1 :: "bool" where
  "llabs_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (x::int).
      ((x < 0) \<longrightarrow>
      ((-100000000000000) <= x) \<longrightarrow>
      (x <= 100000000000000) \<longrightarrow>
      ((-x) = (Zabs x))))"

abbreviation llabs_return_wit_2 :: "bool" where
  "llabs_return_wit_2 \<equiv>
    (
(\<forall> (x::int).
      ((x >= 0) \<longrightarrow>
      ((-100000000000000) <= x) \<longrightarrow>
      (x <= 100000000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(x = (Zabs x))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int).
      ((x >= 0) \<longrightarrow>
      ((-100000000000000) <= x) \<longrightarrow>
      (x <= 100000000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(x = (Zabs x))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation llabs_return_wit_2_split_goal_1 :: "bool" where
  "llabs_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (x::int).
      ((x >= 0) \<longrightarrow>
      ((-100000000000000) <= x) \<longrightarrow>
      (x <= 100000000000000) \<longrightarrow>
      (x = (Zabs x))))"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int).
      ((n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> (((-1000000000) <= (Znth i input 0)) & ((Znth i input 0) <= 1000000000)))) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''sum''))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (Int64Array.full a n input)
  ** (Int64Array.undef_seg a n (100005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int).
      ((n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> (((-1000000000) <= (Znth i input 0)) & ((Znth i input 0) <= 1000000000)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''sum'') 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (Int64Array.full a n input)
  ** (Int64Array.undef_seg a n (100005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int) (sum_2::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((-1000000000) <= (Znth k input 0)) & ((Znth k input 0) <= 1000000000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (sum_2 = (ListLib.sum (sublist (0::int) i input :: (int list)) :: int)) \<longrightarrow>
      (((-1000000000) * i) <= sum_2) \<longrightarrow>
      (sum_2 <= (1000000000 * i)) \<longrightarrow>
      ((  (Int64Array.full a n input)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''sum'') (sum_2 + (Znth i input 0)))
  ** (Int64Array.undef_seg a n (100005::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int) (sum_2::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((-1000000000) <= (Znth k input 0)) & ((Znth k input 0) <= 1000000000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (sum_2 = (ListLib.sum (sublist (0::int) i input :: (int list)) :: int)) \<longrightarrow>
      (((-1000000000) * i) <= sum_2) \<longrightarrow>
      (sum_2 <= (1000000000 * i)) \<longrightarrow>
      ((  (Int64Array.full a n input)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''sum'') (sum_2 + (Znth i input 0)))
  ** (Int64Array.undef_seg a n (100005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int) (sum_2::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((-1000000000) <= (Znth k input 0)) & ((Znth k input 0) <= 1000000000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (sum_2 = (ListLib.sum (sublist (0::int) i input :: (int list)) :: int)) \<longrightarrow>
      (((-1000000000) * i) <= sum_2) \<longrightarrow>
      (sum_2 <= (1000000000 * i)) \<longrightarrow>
      ((  (Int64Array.full a n input)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''sum'') sum_2)
  ** (Int64Array.undef_seg a n (100005::int))) |-- (  \<lceil>((sum_2 + (Znth i input 0)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (sum_2 + (Znth i input 0)))\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int).
      ((n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> (((-1000000000) <= (Znth i input 0)) & ((Znth i input 0) <= 1000000000)))) \<longrightarrow>
      ((  (Int64Array.full a n input)
  ** (Int64Array.undef_seg a n (100005::int))) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((-1000000000) <= (Znth k input 0)) & ((Znth k input 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 = (ListLib.sum (sublist (0::int) (0::int) input :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(((-(1000000000::int)) * 0) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= (1000000000 * 0))\<rceil>\<^sub>p
  &&  (Int64Array.full a n input)
  ** (Int64Array.undef_seg a n (100005::int))))))) \<or>
(
(\<forall> (input::(int list)) (n::int).
      ((n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 100000) \<longrightarrow>
      (\<forall> i_id470::int. (((0 <= i_id470) & (i_id470 < (Zlength input))) \<longrightarrow> (((-1000000000) <= (Znth i_id470 input 0)) & ((Znth i_id470 input 0) <= 1000000000)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (ListLib.sum (sublist (0::int) (0::int) input :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int).
      ((n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> (((-1000000000) <= (Znth i input 0)) & ((Znth i input 0) <= 1000000000)))) \<longrightarrow>
      (0 = (ListLib.sum (sublist (0::int) (0::int) input :: (int list)) :: int))))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (i::int) (sum_2::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((-1000000000) <= (Znth k input 0)) & ((Znth k input 0) <= 1000000000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (sum_2 = (ListLib.sum (sublist (0::int) i input :: (int list)) :: int)) \<longrightarrow>
      (((-1000000000) * i) <= sum_2) \<longrightarrow>
      (sum_2 <= (1000000000 * i)) \<longrightarrow>
      ((  (Int64Array.full a n input)
  ** (Int64Array.undef_seg a n (100005::int))) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id473::int. (((0 <= k_id473) & (k_id473 < n)) \<longrightarrow> (((-1000000000) <= (Znth k_id473 input 0)) & ((Znth k_id473 input 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((sum_2 + (Znth i input 0)) = (ListLib.sum (sublist (0::int) (i + 1) input :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(((-1000000000) * (i + 1)) <= (sum_2 + (Znth i input 0)))\<rceil>\<^sub>p &&
  \<lceil>((sum_2 + (Znth i input 0)) <= (1000000000 * (i + 1)))\<rceil>\<^sub>p
  &&  (Int64Array.full a n input)
  ** (Int64Array.undef_seg a n (100005::int))))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (i::int) (sum_2::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      (\<forall> k_id474::int. (((0 <= k_id474) & (k_id474 < n)) \<longrightarrow> (((-1000000000) <= (Znth k_id474 input 0)) & ((Znth k_id474 input 0) <= 1000000000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (sum_2 = (ListLib.sum (sublist (0::int) i input :: (int list)) :: int)) \<longrightarrow>
      (((-1000000000) * i) <= sum_2) \<longrightarrow>
      (sum_2 <= (1000000000 * i)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((-1000000000) * (i + 1)) <= (sum_2 + (Znth i input 0)))\<rceil>\<^sub>p &&
  \<lceil>((sum_2 + (Znth i input 0)) = (ListLib.sum (sublist (0::int) (i + 1) input :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (i::int) (sum_2::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((-1000000000) <= (Znth k input 0)) & ((Znth k input 0) <= 1000000000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (sum_2 = (ListLib.sum (sublist (0::int) i input :: (int list)) :: int)) \<longrightarrow>
      (((-1000000000) * i) <= sum_2) \<longrightarrow>
      (sum_2 <= (1000000000 * i)) \<longrightarrow>
      (((-1000000000) * (i + 1)) <= (sum_2 + (Znth i input 0)))))"

abbreviation solver_entail_wit_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (input::(int list)) (n::int) (i::int) (sum_2::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((-1000000000) <= (Znth k input 0)) & ((Znth k input 0) <= 1000000000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (sum_2 = (ListLib.sum (sublist (0::int) i input :: (int list)) :: int)) \<longrightarrow>
      (((-1000000000) * i) <= sum_2) \<longrightarrow>
      (sum_2 <= (1000000000 * i)) \<longrightarrow>
      ((sum_2 + (Znth i input 0)) = (ListLib.sum (sublist (0::int) (i + 1) input :: (int list)) :: int))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (i::int) (sum_2::int) (retval::int).
      ((retval = (Zabs sum_2)) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((-1000000000) <= (Znth k input 0)) & ((Znth k input 0) <= 1000000000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (sum_2 = (ListLib.sum (sublist (0::int) i input :: (int list)) :: int)) \<longrightarrow>
      (((-1000000000) * i) <= sum_2) \<longrightarrow>
      (sum_2 <= (1000000000 * i)) \<longrightarrow>
      ((  (Int64Array.full a n input)
  ** (Int64Array.undef_seg a n (100005::int))) |-- (  \<lceil>(Spec input retval)\<rceil>\<^sub>p
  &&  (Int64Array.full a n input)
  ** (Int64Array.undef_seg a n (100005::int))))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (i::int) (sum_2::int) (retval::int).
      ((retval = (Zabs sum_2)) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      (\<forall> k_id478::int. (((0 <= k_id478) & (k_id478 < n)) \<longrightarrow> (((-1000000000) <= (Znth k_id478 input 0)) & ((Znth k_id478 input 0) <= 1000000000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (sum_2 = (ListLib.sum (sublist (0::int) i input :: (int list)) :: int)) \<longrightarrow>
      (((-1000000000) * i) <= sum_2) \<longrightarrow>
      (sum_2 <= (1000000000 * i)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec input retval)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (i::int) (sum_2::int) (retval::int).
      ((retval = (Zabs sum_2)) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((-1000000000) <= (Znth k input 0)) & ((Znth k input 0) <= 1000000000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (sum_2 = (ListLib.sum (sublist (0::int) i input :: (int list)) :: int)) \<longrightarrow>
      (((-1000000000) * i) <= sum_2) \<longrightarrow>
      (sum_2 <= (1000000000 * i)) \<longrightarrow>
      (Spec input retval)))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int) (sum_2::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((-1000000000) <= (Znth k input 0)) & ((Znth k input 0) <= 1000000000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (sum_2 = (ListLib.sum (sublist (0::int) i input :: (int list)) :: int)) \<longrightarrow>
      (((-1000000000) * i) <= sum_2) \<longrightarrow>
      (sum_2 <= (1000000000 * i)) \<longrightarrow>
      ((  (Int64Array.full a n input)
  ** (Int64Array.undef_seg a n (100005::int))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id481::int. (((0 <= k_id481) & (k_id481 < n)) \<longrightarrow> (((-1000000000) <= (Znth k_id481 input 0)) & ((Znth k_id481 input 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(sum_2 = (ListLib.sum (sublist (0::int) i input :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(((-1000000000) * i) <= sum_2)\<rceil>\<^sub>p &&
  \<lceil>(sum_2 <= (1000000000 * i))\<rceil>\<^sub>p
  &&  (store_int64 (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int64)))) (Znth i input 0))
  ** (Int64Array.missing_i a i (0::int) n input)
  ** (Int64Array.undef_seg a n (100005::int))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int) (sum_2::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((-1000000000) <= (Znth k input 0)) & ((Znth k input 0) <= 1000000000)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (sum_2 = (ListLib.sum (sublist (0::int) i input :: (int list)) :: int)) \<longrightarrow>
      (((-1000000000) * i) <= sum_2) \<longrightarrow>
      (sum_2 <= (1000000000 * i)) \<longrightarrow>
      ((  (Int64Array.full a n input)
  ** (Int64Array.undef_seg a n (100005::int))) |-- (  \<lceil>((-100000000000000) <= sum_2)\<rceil>\<^sub>p &&
  \<lceil>(sum_2 <= 100000000000000)\<rceil>\<^sub>p &&
  \<lceil>(i >= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id483::int. (((0 <= k_id483) & (k_id483 < n)) \<longrightarrow> (((-1000000000) <= (Znth k_id483 input 0)) & ((Znth k_id483 input 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(sum_2 = (ListLib.sum (sublist (0::int) i input :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(((-1000000000) * i) <= sum_2)\<rceil>\<^sub>p &&
  \<lceil>(sum_2 <= (1000000000 * i))\<rceil>\<^sub>p
  &&  (Int64Array.full a n input)
  ** (Int64Array.undef_seg a n (100005::int))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Int64Array.missing_i", "Spec", "sublist", "ListLib.sum", "Int64Array.undef_seg", "Int64Array.full", "Zlength", "Zabs"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P002_1747A_two_groups_goal_Operations 
+
  assumes proof_of_llabs_safety_wit_1: "llabs_safety_wit_1"
  and proof_of_llabs_safety_wit_2: "llabs_safety_wit_2"
  and proof_of_llabs_return_wit_1: "llabs_return_wit_1"
  and proof_of_llabs_return_wit_2: "llabs_return_wit_2"
  and proof_of_solver_safety_wit_1: "solver_safety_wit_1"
  and proof_of_solver_safety_wit_2: "solver_safety_wit_2"
  and proof_of_solver_safety_wit_3: "solver_safety_wit_3"
  and proof_of_solver_safety_wit_4: "solver_safety_wit_4"
  and proof_of_solver_safety_wit_5: "solver_safety_wit_5"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"

end
