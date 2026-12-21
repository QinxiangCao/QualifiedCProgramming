theory P017_753A_santa_claus_and_candies_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P017_753A_santa_claus_and_candies_lib"
begin

named_theorems P017_753A_santa_claus_and_candies_goal_vc_proofs "Primary VC proofs"

locale P017_753A_santa_claus_and_candies_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (n::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''k'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (IntArray.undef_full out n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (n::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''used''))
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (IntArray.undef_full out n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (n::int) (out::int) (k::int) (used::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** (IntArray.undef_full out n)) |-- (  \<lceil>((used + (k + 1)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (used + (k + 1)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (n::int) (out::int) (k::int) (used::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** (IntArray.undef_full out n)) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (n::int) (out::int) (k::int) (used::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** (IntArray.undef_full out n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (n::int) (out::int) (k::int) (used::int).
      (((used + (k + 1)) <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** (IntArray.undef_full out n)) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (n::int) (out::int) (k::int) (used::int).
      (((used + (k + 1)) <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** (IntArray.undef_full out n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (n::int) (out::int) (k::int) (used::int).
      (((used + (k + 1)) <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** (IntArray.undef_full out n)) |-- (  \<lceil>((used + (k + 1)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (used + (k + 1)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (n::int) (out::int) (k::int) (used::int).
      (((used + (k + 1)) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** (IntArray.undef_full out n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i < k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  (IntArray.seg out (0::int) (i + 1) (written @ ((i + 1) # ([] :: int list))))
  ** (IntArray.undef_seg out (i + 1) n)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i < k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  (IntArray.seg out (0::int) (i + 1) (written @ ((i + 1) # ([] :: int list))))
  ** (IntArray.undef_seg out (i + 1) n)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i < k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.seg out (0::int) i written)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i < k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.seg out (0::int) i written)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i >= k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** (IntArray.seg out (0::int) i written)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>((k - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_15 :: "bool" where
  "solver_safety_wit_15 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i >= k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** (IntArray.seg out (0::int) i written)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16 :: "bool" where
  "solver_safety_wit_16 \<equiv>
    (
(\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i >= k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  (IntArray.seg out (0::int) i written)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>(((Znth ((k - 1) - 0) written 0) + (n - used)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth ((k - 1) - 0) written 0) + (n - used)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i >= k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  (IntArray.seg out (0::int) i written)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>(((Znth ((k - 1) - 0) written 0) + (n - used)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth ((k - 1) - 0) written 0) + (n - used)))\<rceil>\<^sub>p)))))"

abbreviation solver_safety_wit_16_split_goal_1 :: "bool" where
  "solver_safety_wit_16_split_goal_1 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i >= k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  (IntArray.seg out (0::int) i written)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>(((Znth ((k - 1) - 0) written 0) + (n - used)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16_split_goal_2 :: "bool" where
  "solver_safety_wit_16_split_goal_2 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i >= k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  (IntArray.seg out (0::int) i written)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>((INT_MIN) <= ((Znth ((k - 1) - 0) written 0) + (n - used)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_17 :: "bool" where
  "solver_safety_wit_17 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i >= k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  (IntArray.seg out (0::int) i written)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''used'') used)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>((n - used) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (n - used))\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (n::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      ((  (IntArray.undef_full out n)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 = (triangular (0::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p
  &&  (IntArray.undef_full out n)))))) \<or>
(
(\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (triangular (0::int) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (0 = (triangular (0::int) :: int))))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (n::int) (out::int) (k::int) (used::int).
      (((used + (k + 1)) <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      ((  (IntArray.undef_full out n)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (k + 1))\<rceil>\<^sub>p &&
  \<lceil>((k + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((used + (k + 1)) = (triangular (k + 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (used + (k + 1)))\<rceil>\<^sub>p &&
  \<lceil>((used + (k + 1)) <= n)\<rceil>\<^sub>p
  &&  (IntArray.undef_full out n)))))) \<or>
(
(\<forall> (n::int) (k::int) (used::int).
      (((used + (k + 1)) <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((used + (k + 1)) = (triangular (k + 1) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (n::int) (k::int) (used::int).
      (((used + (k + 1)) <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      ((used + (k + 1)) = (triangular (k + 1) :: int))))"

abbreviation solver_entail_wit_3 :: "bool" where
  "solver_entail_wit_3 \<equiv>
    (
(\<forall> (n::int) (out::int) (k::int) (used::int).
      (((used + (k + 1)) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      ((  (IntArray.undef_full out n)) |-- (  EX written::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(used = (triangular k :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= used)\<rceil>\<^sub>p &&
  \<lceil>(used <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < (used + (k + 1)))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(CandyPrefix (0::int) written)\<rceil>\<^sub>p
  &&  (IntArray.seg out (0::int) (0::int) written)
  ** (IntArray.undef_seg out (0::int) n)))))) \<or>
(
(\<forall> (n::int) (k::int) (used::int).
      (((used + (k + 1)) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(CandyPrefix (0::int) ([] :: int list))\<rceil>\<^sub>p &&
  \<lceil>(1 <= k)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_3_split_goal_1 :: "bool" where
  "solver_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (n::int) (k::int) (used::int).
      (((used + (k + 1)) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (CandyPrefix (0::int) ([] :: int list))))"

abbreviation solver_entail_wit_3_split_goal_2 :: "bool" where
  "solver_entail_wit_3_split_goal_2 \<equiv>
    (\<forall> (n::int) (k::int) (used::int).
      (((used + (k + 1)) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (1 <= k)))"

abbreviation solver_entail_wit_4 :: "bool" where
  "solver_entail_wit_4 \<equiv>
    (
(\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i < k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  (IntArray.seg out (0::int) (i + 1) (written @ ((i + 1) # ([] :: int list))))
  ** (IntArray.undef_seg out (i + 1) n)) |-- (  EX written_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(used = (triangular k :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= used)\<rceil>\<^sub>p &&
  \<lceil>(used <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < (used + (k + 1)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= k)\<rceil>\<^sub>p &&
  \<lceil>(CandyPrefix (i + 1) written_2)\<rceil>\<^sub>p
  &&  (IntArray.seg out (0::int) (i + 1) written_2)
  ** (IntArray.undef_seg out (i + 1) n)))))) \<or>
(
(\<forall> (n::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i < k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(CandyPrefix (i + 1) (written @ ((i + 1) # ([] :: int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_split_goal_1 :: "bool" where
  "solver_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (n::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i < k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      (CandyPrefix (i + 1) (written @ ((i + 1) # ([] :: int list))))))"

abbreviation solver_entail_wit_5 :: "bool" where
  "solver_entail_wit_5 \<equiv>
    (
(\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i >= k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  (IntArray.full out i (replace_Znth (k - 1) ((Znth ((k - 1) - 0) written 0) + (n - used)) written :: (int list)))
  ** (IntArray.undef_seg out i n)) |-- (  EX out_spec::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(used = (triangular k :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= used)\<rceil>\<^sub>p &&
  \<lceil>(used <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < (used + (k + 1)))\<rceil>\<^sub>p &&
  \<lceil>(GreedyCandyPlan n k out_spec)\<rceil>\<^sub>p &&
  \<lceil>(Spec n out_spec)\<rceil>\<^sub>p
  &&  (IntArray.full out k out_spec)
  ** (IntArray.undef_seg out k n)))))) \<or>
(
(\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i >= k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  (IntArray.full out i (replace_Znth (k - 1) ((Znth ((k - 1) - 0) written 0) + (n - used)) written :: (int list)))) |-- (  EX out_spec::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(used = (triangular k :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= used)\<rceil>\<^sub>p &&
  \<lceil>(used <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < (used + (k + 1)))\<rceil>\<^sub>p &&
  \<lceil>(GreedyCandyPlan n k out_spec)\<rceil>\<^sub>p &&
  \<lceil>(Spec n out_spec)\<rceil>\<^sub>p
  &&  (IntArray.full out k out_spec))))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (n::int) (out::int) (out_spec::(int list)) (k::int) (used::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (GreedyCandyPlan n k out_spec) \<longrightarrow>
      (Spec n out_spec) \<longrightarrow>
      ((  (IntArray.full out k out_spec)
  ** (IntArray.undef_seg out k n)) |-- (  EX out_spec_2::(int list).
  \<lceil>(Spec n out_spec_2)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength out_spec_2))\<rceil>\<^sub>p
  &&  (IntArray.full out (Zlength out_spec_2) out_spec_2)
  ** (IntArray.undef_seg out (Zlength out_spec_2) n)))))) \<or>
(
(\<forall> (n::int) (out::int) (out_spec::(int list)) (k::int) (used::int).
      ((1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (GreedyCandyPlan n k out_spec) \<longrightarrow>
      (Spec n out_spec) \<longrightarrow>
      ((  (IntArray.full out k out_spec)
  ** (IntArray.undef_seg out k n)) |-- (  EX out_spec_2::(int list).
  \<lceil>(Spec n out_spec_2)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength out_spec_2))\<rceil>\<^sub>p
  &&  (IntArray.full out (Zlength out_spec_2) out_spec_2)
  ** (IntArray.undef_seg out (Zlength out_spec_2) n))))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i < k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  (IntArray.seg out (0::int) i written)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>(i < k)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(used = (triangular k :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= used)\<rceil>\<^sub>p &&
  \<lceil>(used <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < (used + (k + 1)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= k)\<rceil>\<^sub>p &&
  \<lceil>(CandyPrefix i written)\<rceil>\<^sub>p
  &&  ((out + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg out (i + 1) n)
  ** (IntArray.seg out (0::int) i written)))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i >= k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  (IntArray.seg out (0::int) i written)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>(i >= k)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(used = (triangular k :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= used)\<rceil>\<^sub>p &&
  \<lceil>(used <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < (used + (k + 1)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= k)\<rceil>\<^sub>p &&
  \<lceil>(CandyPrefix i written)\<rceil>\<^sub>p
  &&  ((out + ((k - 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth ((k - 1) - 0) written 0))
  ** (IntArray.missing_i out (k - 1) (0::int) i written)
  ** (IntArray.undef_seg out i n)))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (n::int) (out::int) (written::(int list)) (k::int) (used::int) (i::int).
      ((i >= k) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (1 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (used = (triangular k :: int)) \<longrightarrow>
      (0 <= used) \<longrightarrow>
      (used <= n) \<longrightarrow>
      (n < (used + (k + 1))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= k) \<longrightarrow>
      (CandyPrefix i written) \<longrightarrow>
      ((  (IntArray.seg out (0::int) i written)
  ** (IntArray.undef_seg out i n)) |-- (  \<lceil>(i >= k)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(used = (triangular k :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= used)\<rceil>\<^sub>p &&
  \<lceil>(used <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < (used + (k + 1)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= k)\<rceil>\<^sub>p &&
  \<lceil>(CandyPrefix i written)\<rceil>\<^sub>p
  &&  ((out + ((k - 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i out (k - 1) (0::int) i written)
  ** (IntArray.undef_seg out i n)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "Zlength", "Spec", "GreedyCandyPlan", "replace_Znth", "IntArray.full", "IntArray.undef_seg", "IntArray.seg", "CandyPrefix", "triangular", "IntArray.undef_full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P017_753A_santa_claus_and_candies_goal_Operations 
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
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_entail_wit_3: "solver_entail_wit_3"
  and proof_of_solver_entail_wit_4: "solver_entail_wit_4"
  and proof_of_solver_entail_wit_5: "solver_entail_wit_5"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"

end
