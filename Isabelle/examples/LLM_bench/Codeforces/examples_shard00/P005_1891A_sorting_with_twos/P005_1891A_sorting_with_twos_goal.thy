theory P005_1891A_sorting_with_twos_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P005_1891A_sorting_with_twos_lib"
begin

named_theorems P005_1891A_sorting_with_twos_goal_vc_proofs "Primary VC proofs"

locale P005_1891A_sorting_with_twos_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation is_power_of_two_safety_wit_1 :: "bool" where
  "is_power_of_two_safety_wit_1 \<equiv>
    (\<forall> (x::int).
      ((1 <= x) \<longrightarrow>
      (x <= 20) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation is_power_of_two_safety_wit_2 :: "bool" where
  "is_power_of_two_safety_wit_2 \<equiv>
    (\<forall> (x::int).
      ((x <= 0) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 20) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation is_power_of_two_safety_wit_3 :: "bool" where
  "is_power_of_two_safety_wit_3 \<equiv>
    (\<forall> (x::int).
      ((x > 0) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 20) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>((x - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (x - 1))\<rceil>\<^sub>p))))"

abbreviation is_power_of_two_safety_wit_4 :: "bool" where
  "is_power_of_two_safety_wit_4 \<equiv>
    (\<forall> (x::int).
      ((x > 0) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 20) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation is_power_of_two_safety_wit_5 :: "bool" where
  "is_power_of_two_safety_wit_5 \<equiv>
    (\<forall> (x::int).
      ((x > 0) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 20) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation is_power_of_two_return_wit_1 :: "bool" where
  "is_power_of_two_return_wit_1 \<equiv>
    (
(\<forall> (x::int).
      (((x AND (x - 1)) ~= 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 20) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((0::int) = 0)\<rceil>\<^sub>p &&
  \<lceil>(NonPowerOfTwo x)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int).
      (((x AND (x - 1)) ~= 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 20) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(NonPowerOfTwo x)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation is_power_of_two_return_wit_1_split_goal_1 :: "bool" where
  "is_power_of_two_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (x::int).
      (((x AND (x - 1)) ~= 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 20) \<longrightarrow>
      (NonPowerOfTwo x)))"

abbreviation is_power_of_two_return_wit_2 :: "bool" where
  "is_power_of_two_return_wit_2 \<equiv>
    (
(\<forall> (x::int).
      (((x AND (x - 1)) = 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 20) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((1::int) = 1)\<rceil>\<^sub>p &&
  \<lceil>(PowerOfTwoPrefix x x)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int).
      (((x AND (x - 1)) = 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 20) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(PowerOfTwoPrefix x x)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation is_power_of_two_return_wit_2_split_goal_1 :: "bool" where
  "is_power_of_two_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (x::int).
      (((x AND (x - 1)) = 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 20) \<longrightarrow>
      (PowerOfTwoPrefix x x)))"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int).
      ((n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 20) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((0 <= (Znth i input 0)) & ((Znth i input 0) <= 1000)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (retval = 0) \<longrightarrow>
      (NonPowerOfTwo i) \<longrightarrow>
      ((Znth (i - 1) input 0) > (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  (IntArray.full a n input)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int) (retval::int).
      ((retval = 0) \<longrightarrow>
      (retval = 1) \<longrightarrow>
      (PowerOfTwoPrefix i i) \<longrightarrow>
      ((Znth (i - 1) input 0) > (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  (IntArray.full a n input)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int) (retval::int).
      ((retval = 0) \<longrightarrow>
      (retval = 0) \<longrightarrow>
      (NonPowerOfTwo i) \<longrightarrow>
      ((Znth (i - 1) input 0) > (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  (IntArray.full a n input)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int).
      (((Znth (i - 1) input 0) <= (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  (IntArray.full a n input)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int).
      (((Znth (i - 1) input 0) <= (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  (IntArray.full a n input)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (retval = 1) \<longrightarrow>
      (PowerOfTwoPrefix i i) \<longrightarrow>
      ((Znth (i - 1) input 0) > (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  (IntArray.full a n input)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (retval = 1) \<longrightarrow>
      (PowerOfTwoPrefix i i) \<longrightarrow>
      ((Znth (i - 1) input 0) > (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  (IntArray.full a n input)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int).
      ((n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 20) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((0 <= (Znth i input 0)) & ((Znth i input 0) <= 1000)))) \<longrightarrow>
      ((  (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>(n = (Zlength input))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 20)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(SortingWithTwosPrefix input (1::int))\<rceil>\<^sub>p
  &&  (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))))))) \<or>
(
(\<forall> (input::(int list)) (n::int).
      ((n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 20) \<longrightarrow>
      (\<forall> i_id475::int. (((0 <= i_id475) & (i_id475 < (Zlength input))) \<longrightarrow> ((0 <= (Znth i_id475 input 0)) & ((Znth i_id475 input 0) <= 1000)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SortingWithTwosPrefix input (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int).
      ((n = (Zlength input)) \<longrightarrow>
      (1 <= (Zlength input)) \<longrightarrow>
      ((Zlength input) <= 20) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength input))) \<longrightarrow> ((0 <= (Znth i input 0)) & ((Znth i input 0) <= 1000)))) \<longrightarrow>
      (SortingWithTwosPrefix input (1::int))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (i::int).
      (((Znth (i - 1) input 0) <= (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>(n = (Zlength input))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 20)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id478::int. (((0 <= k_id478) & (k_id478 < n)) \<longrightarrow> ((0 <= (Znth k_id478 input 0)) & ((Znth k_id478 input 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(SortingWithTwosPrefix input (i + 1))\<rceil>\<^sub>p
  &&  (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (i::int).
      (((Znth (i - 1) input 0) <= (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k_id479::int. (((0 <= k_id479) & (k_id479 < n)) \<longrightarrow> ((0 <= (Znth k_id479 input 0)) & ((Znth k_id479 input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SortingWithTwosPrefix input (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_1_split_goal_1 :: "bool" where
  "solver_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (i::int).
      (((Znth (i - 1) input 0) <= (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      (SortingWithTwosPrefix input (i + 1))))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (retval = 1) \<longrightarrow>
      (PowerOfTwoPrefix i i) \<longrightarrow>
      ((Znth (i - 1) input 0) > (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>(n = (Zlength input))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 20)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id482::int. (((0 <= k_id482) & (k_id482 < n)) \<longrightarrow> ((0 <= (Znth k_id482 input 0)) & ((Znth k_id482 input 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(SortingWithTwosPrefix input (i + 1))\<rceil>\<^sub>p
  &&  (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (retval = 1) \<longrightarrow>
      (PowerOfTwoPrefix i i) \<longrightarrow>
      ((Znth (i - 1) input 0) > (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k_id483::int. (((0 <= k_id483) & (k_id483 < n)) \<longrightarrow> ((0 <= (Znth k_id483 input 0)) & ((Znth k_id483 input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SortingWithTwosPrefix input (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (retval = 1) \<longrightarrow>
      (PowerOfTwoPrefix i i) \<longrightarrow>
      ((Znth (i - 1) input 0) > (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      (SortingWithTwosPrefix input (i + 1))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>(Spec input (1::int))\<rceil>\<^sub>p
  &&  (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k_id486::int. (((0 <= k_id486) & (k_id486 < n)) \<longrightarrow> ((0 <= (Znth k_id486 input 0)) & ((Znth k_id486 input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec input (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      (Spec input (1::int))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (i::int) (retval::int).
      ((retval = 0) \<longrightarrow>
      (retval = 0) \<longrightarrow>
      (NonPowerOfTwo i) \<longrightarrow>
      ((Znth (i - 1) input 0) > (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>(Spec input (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (i::int) (retval::int).
      ((retval = 0) \<longrightarrow>
      (retval = 0) \<longrightarrow>
      (NonPowerOfTwo i) \<longrightarrow>
      ((Znth (i - 1) input 0) > (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k_id489::int. (((0 <= k_id489) & (k_id489 < n)) \<longrightarrow> ((0 <= (Znth k_id489 input 0)) & ((Znth k_id489 input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec input (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (i::int) (retval::int).
      ((retval = 0) \<longrightarrow>
      (retval = 0) \<longrightarrow>
      (NonPowerOfTwo i) \<longrightarrow>
      ((Znth (i - 1) input 0) > (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      (Spec input (0::int))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength input))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 20)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id492::int. (((0 <= k_id492) & (k_id492 < n)) \<longrightarrow> ((0 <= (Znth k_id492 input 0)) & ((Znth k_id492 input 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(SortingWithTwosPrefix input i)\<rceil>\<^sub>p
  &&  ((a + ((i - 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (i - 1) input 0))
  ** (IntArray.missing_i a (i - 1) (0::int) n input)
  ** (IntArray.undef_seg a n (20::int))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength input))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 20)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id494::int. (((0 <= k_id494) & (k_id494 < n)) \<longrightarrow> ((0 <= (Znth k_id494 input 0)) & ((Znth k_id494 input 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(SortingWithTwosPrefix input i)\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i input 0))
  ** (IntArray.missing_i a i (0::int) n input)
  ** (IntArray.undef_seg a n (20::int))))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (i::int).
      (((Znth (i - 1) input 0) > (Znth i input 0)) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength input)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 20) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k input 0)) & ((Znth k input 0) <= 1000)))) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (SortingWithTwosPrefix input i) \<longrightarrow>
      ((  (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))) |-- (  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= 20)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) input 0) > (Znth i input 0))\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength input))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 20)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id496::int. (((0 <= k_id496) & (k_id496 < n)) \<longrightarrow> ((0 <= (Znth k_id496 input 0)) & ((Znth k_id496 input 0) <= 1000))))\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(SortingWithTwosPrefix input i)\<rceil>\<^sub>p
  &&  (IntArray.full a n input)
  ** (IntArray.undef_seg a n (20::int))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "Spec", "SortingWithTwosPrefix", "IntArray.undef_seg", "IntArray.full", "Zlength", "PowerOfTwoPrefix", "NonPowerOfTwo"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P005_1891A_sorting_with_twos_goal_Operations 
+
  assumes proof_of_is_power_of_two_safety_wit_1: "is_power_of_two_safety_wit_1"
  and proof_of_is_power_of_two_safety_wit_2: "is_power_of_two_safety_wit_2"
  and proof_of_is_power_of_two_safety_wit_3: "is_power_of_two_safety_wit_3"
  and proof_of_is_power_of_two_safety_wit_4: "is_power_of_two_safety_wit_4"
  and proof_of_is_power_of_two_safety_wit_5: "is_power_of_two_safety_wit_5"
  and proof_of_is_power_of_two_return_wit_1: "is_power_of_two_return_wit_1"
  and proof_of_is_power_of_two_return_wit_2: "is_power_of_two_return_wit_2"
  and proof_of_solver_safety_wit_1: "solver_safety_wit_1"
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
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"

end
