theory rmq_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "rmq_lib"
begin

named_theorems rmq_goal_vc_proofs "Primary VC proofs"

locale rmq_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all"), ("greater_eq", "Orderings.greater_eq")]\<close>

abbreviation build_safety_wit_1 :: "bool" where
  "build_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (st0::(int list)) (arr::int) (n::int) (K::int) (st::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (Forall ((<=) (INT_MIN) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) INT_MAX :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''idx'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st0)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_2 :: "bool" where
  "build_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (idx::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= idx) \<longrightarrow>
      (idx <= (n * K)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> idx)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((n * K) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (n * K))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_3 :: "bool" where
  "build_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (idx::int).
      ((idx < (n * K)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= idx) \<longrightarrow>
      (idx <= (n * K)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> idx)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_4 :: "bool" where
  "build_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (idx::int).
      ((idx < (n * K)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= idx) \<longrightarrow>
      (idx <= (n * K)) \<longrightarrow>
      ((  (IntArray.full st (n * K) (replace_Znth idx (0::int) st_l :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> idx)
  ** (IntArray.full arr n l)) |-- (  \<lceil>((idx + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (idx + 1))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_5 :: "bool" where
  "build_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (idx::int).
      ((idx < (n * K)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= idx) \<longrightarrow>
      (idx <= (n * K)) \<longrightarrow>
      ((  (IntArray.full st (n * K) (replace_Znth idx (0::int) st_l :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''idx'') # INT |-> idx)
  ** (IntArray.full arr n l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_6 :: "bool" where
  "build_safety_wit_6 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (idx::int).
      ((idx >= (n * K)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= idx) \<longrightarrow>
      (idx <= (n * K)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_7 :: "bool" where
  "build_safety_wit_7 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= (i * K)) \<longrightarrow>
      ((i * K) < (n * K)) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((i * K) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * K))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_8 :: "bool" where
  "build_safety_wit_8 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= (i * K)) \<longrightarrow>
      ((i * K) < (n * K)) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      ((  (IntArray.full st (n * K) (replace_Znth (i * K) (Znth i l 0) st_l :: (int list)))
  ** (IntArray.full arr n l)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_9 :: "bool" where
  "build_safety_wit_9 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= (i * K)) \<longrightarrow>
      ((i * K) < (n * K)) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      ((  (IntArray.full st (n * K) (replace_Znth (i * K) (Znth i l 0) st_l :: (int list)))
  ** (IntArray.full arr n l)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_10 :: "bool" where
  "build_safety_wit_10 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''half'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_11 :: "bool" where
  "build_safety_wit_11 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''len'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_12 :: "bool" where
  "build_safety_wit_12 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> 2)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_13 :: "bool" where
  "build_safety_wit_13 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int).
      ((j < K) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_14 :: "bool" where
  "build_safety_wit_14 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((i + len) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + len))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((i + len) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + len))\<rceil>\<^sub>p)))))"

abbreviation build_safety_wit_14_split_goal_1 :: "bool" where
  "build_safety_wit_14_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((i + len) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_14_split_goal_2 :: "bool" where
  "build_safety_wit_14_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((INT_MIN) <= (i + len))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_15 :: "bool" where
  "build_safety_wit_15 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((((i * K) + j) - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((i * K) + j) - 1))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_16 :: "bool" where
  "build_safety_wit_16 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(((i * K) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i * K) + j))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_17 :: "bool" where
  "build_safety_wit_17 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((i * K) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * K))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_18 :: "bool" where
  "build_safety_wit_18 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_19 :: "bool" where
  "build_safety_wit_19 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''b'') # INT |->_)
  ** (IntArray.full st (n * K) st_l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (Znth (((i * K) + j) - 1) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)) |-- (  \<lceil>(((((i + half) * K) + j) - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((((i + half) * K) + j) - 1))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_20 :: "bool" where
  "build_safety_wit_20 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''b'') # INT |->_)
  ** (IntArray.full st (n * K) st_l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (Znth (((i * K) + j) - 1) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)) |-- (  \<lceil>((((i + half) * K) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((i + half) * K) + j))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_21 :: "bool" where
  "build_safety_wit_21 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''b'') # INT |->_)
  ** (IntArray.full st (n * K) st_l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (Znth (((i * K) + j) - 1) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)) |-- (  \<lceil>(((i + half) * K) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i + half) * K))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_22 :: "bool" where
  "build_safety_wit_22 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''b'') # INT |->_)
  ** (IntArray.full st (n * K) st_l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (Znth (((i * K) + j) - 1) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)) |-- (  \<lceil>((i + half) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + half))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_23 :: "bool" where
  "build_safety_wit_23 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''b'') # INT |->_)
  ** (IntArray.full st (n * K) st_l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (Znth (((i * K) + j) - 1) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_24 :: "bool" where
  "build_safety_wit_24 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) >= (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full st (n * K) st_l)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> (Znth ((((i + half) * K) + j) - 1) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (Znth (((i * K) + j) - 1) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)) |-- (  \<lceil>(((i * K) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i * K) + j))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_25 :: "bool" where
  "build_safety_wit_25 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) >= (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full st (n * K) st_l)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> (Znth ((((i + half) * K) + j) - 1) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (Znth (((i * K) + j) - 1) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)) |-- (  \<lceil>((i * K) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * K))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_26 :: "bool" where
  "build_safety_wit_26 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) < (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full st (n * K) st_l)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> (Znth ((((i + half) * K) + j) - 1) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (Znth (((i * K) + j) - 1) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)) |-- (  \<lceil>(((i * K) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i * K) + j))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_27 :: "bool" where
  "build_safety_wit_27 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) < (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full st (n * K) st_l)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> (Znth ((((i + half) * K) + j) - 1) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (Znth (((i * K) + j) - 1) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)) |-- (  \<lceil>((i * K) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * K))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_28 :: "bool" where
  "build_safety_wit_28 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) >= (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full st (n * K) (replace_Znth ((i * K) + j) (Znth (((i * K) + j) - 1) st_l 0) st_l :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_29 :: "bool" where
  "build_safety_wit_29 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) >= (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full st (n * K) (replace_Znth ((i * K) + j) (Znth (((i * K) + j) - 1) st_l 0) st_l :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_30 :: "bool" where
  "build_safety_wit_30 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) < (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full st (n * K) (replace_Znth ((i * K) + j) (Znth ((((i + half) * K) + j) - 1) st_l 0) st_l :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_31 :: "bool" where
  "build_safety_wit_31 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) < (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full st (n * K) (replace_Znth ((i * K) + j) (Znth ((((i + half) * K) + j) - 1) st_l 0) st_l :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> half)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full arr n l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_32 :: "bool" where
  "build_safety_wit_32 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((len * 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (len * 2))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((len * 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (len * 2))\<rceil>\<^sub>p)))))"

abbreviation build_safety_wit_32_split_goal_1 :: "bool" where
  "build_safety_wit_32_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((len * 2) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_32_split_goal_2 :: "bool" where
  "build_safety_wit_32_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((INT_MIN) <= (len * 2))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_33 :: "bool" where
  "build_safety_wit_33 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_34 :: "bool" where
  "build_safety_wit_34 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> (len * 2))
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation build_safety_wit_35 :: "bool" where
  "build_safety_wit_35 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''arr'') # PTR |-> arr)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''half'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> (len * 2))
  ** (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation build_entail_wit_1 :: "bool" where
  "build_entail_wit_1 \<equiv>
    (\<forall> (l::(int list)) (st0::(int list)) (arr::int) (n::int) (K::int) (st::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (Forall ((<=) (INT_MIN) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) INT_MAX :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st0)) |-- (  EX st_l::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (n * K))\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)))))"

abbreviation build_entail_wit_2 :: "bool" where
  "build_entail_wit_2 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (idx::int).
      ((idx < (n * K)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= idx) \<longrightarrow>
      (idx <= (n * K)) \<longrightarrow>
      ((  (IntArray.full st (n * K) (replace_Znth idx (0::int) st_l :: (int list)))
  ** (IntArray.full arr n l)) |-- (  EX st_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (idx + 1))\<rceil>\<^sub>p &&
  \<lceil>((idx + 1) <= (n * K))\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l_2)))))"

abbreviation build_entail_wit_3 :: "bool" where
  "build_entail_wit_3 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (idx::int).
      ((idx >= (n * K)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= idx) \<longrightarrow>
      (idx <= (n * K)) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  EX st_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(STBasePrefix l st_l_2 K n (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l_2)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (idx::int).
      ((idx >= (n * K)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= idx) \<longrightarrow>
      (idx <= (n * K)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(STBasePrefix l st_l K n (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation build_entail_wit_3_split_goal_1 :: "bool" where
  "build_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (idx::int).
      ((idx >= (n * K)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= idx) \<longrightarrow>
      (idx <= (n * K)) \<longrightarrow>
      (STBasePrefix l st_l K n (0::int))))"

abbreviation build_entail_wit_4 :: "bool" where
  "build_entail_wit_4 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  EX st_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i * K))\<rceil>\<^sub>p &&
  \<lceil>((i * K) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(STBasePrefix l st_l_2 K n i)\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l_2)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((i * K) < (n * K))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation build_entail_wit_4_split_goal_1 :: "bool" where
  "build_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      ((i * K) < (n * K))))"

abbreviation build_entail_wit_5 :: "bool" where
  "build_entail_wit_5 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= (i * K)) \<longrightarrow>
      ((i * K) < (n * K)) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      ((  (IntArray.full st (n * K) (replace_Znth (i * K) (Znth i l 0) st_l :: (int list)))
  ** (IntArray.full arr n l)) |-- (  EX st_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(STBasePrefix l st_l_2 K n (i + 1))\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l_2)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= (i * K)) \<longrightarrow>
      ((i * K) < (n * K)) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(STBasePrefix l (replace_Znth (i * K) (Znth i l 0) st_l :: (int list)) K n (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation build_entail_wit_5_split_goal_1 :: "bool" where
  "build_entail_wit_5_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= (i * K)) \<longrightarrow>
      ((i * K) < (n * K)) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      (STBasePrefix l (replace_Znth (i * K) (Znth i l 0) st_l :: (int list)) K n (i + 1))))"

abbreviation build_entail_wit_6 :: "bool" where
  "build_entail_wit_6 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  EX st_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(1 = (Power2 ((1::int) - 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(2 = (Power2 (1::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>(STBuiltBeforeLevel l st_l_2 K n (1::int))\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l_2)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(STBuiltBeforeLevel l st_l K n (1::int))\<rceil>\<^sub>p &&
  \<lceil>(2 = (Power2 (1::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>(1 = (Power2 ((1::int) - 1) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation build_entail_wit_6_split_goal_1 :: "bool" where
  "build_entail_wit_6_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n (1::int))))"

abbreviation build_entail_wit_6_split_goal_2 :: "bool" where
  "build_entail_wit_6_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      (2 = (Power2 (1::int) :: int))))"

abbreviation build_entail_wit_6_split_goal_3 :: "bool" where
  "build_entail_wit_6_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      (1 = (Power2 ((1::int) - 1) :: int))))"

abbreviation build_entail_wit_7 :: "bool" where
  "build_entail_wit_7 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int).
      ((j < K) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  EX st_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j < K)\<rceil>\<^sub>p &&
  \<lceil>(half = (Power2 (j - 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(len = (Power2 j :: int))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(STBuiltBeforeLevel l st_l_2 K n j)\<rceil>\<^sub>p &&
  \<lceil>(STLevelPrefix l st_l_2 K n j (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l_2)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int).
      ((j < K) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(STLevelPrefix l st_l K n j (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation build_entail_wit_7_split_goal_1 :: "bool" where
  "build_entail_wit_7_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int).
      ((j < K) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j (0::int))))"

abbreviation build_entail_wit_8 :: "bool" where
  "build_entail_wit_8 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  EX st_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j < K)\<rceil>\<^sub>p &&
  \<lceil>(half = (Power2 (j - 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(len = (Power2 j :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + len) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((i * K) + j) - 1))\<rceil>\<^sub>p &&
  \<lceil>((((i * K) + j) - 1) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((((i + half) * K) + j) - 1))\<rceil>\<^sub>p &&
  \<lceil>(((((i + half) * K) + j) - 1) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * K) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * K) + j) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(STBuiltBeforeLevel l st_l_2 K n j)\<rceil>\<^sub>p &&
  \<lceil>(STLevelPrefix l st_l_2 K n j i)\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l_2)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((i * K) + j) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(((((i + half) * K) + j) - 1) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((((i + half) * K) + j) - 1))\<rceil>\<^sub>p &&
  \<lceil>((((i * K) + j) - 1) < (n * K))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation build_entail_wit_8_split_goal_1 :: "bool" where
  "build_entail_wit_8_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      (((i * K) + j) < (n * K))))"

abbreviation build_entail_wit_8_split_goal_2 :: "bool" where
  "build_entail_wit_8_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K))))"

abbreviation build_entail_wit_8_split_goal_3 :: "bool" where
  "build_entail_wit_8_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1))))"

abbreviation build_entail_wit_8_split_goal_4 :: "bool" where
  "build_entail_wit_8_split_goal_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K))))"

abbreviation build_entail_wit_9_1 :: "bool" where
  "build_entail_wit_9_1 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) >= (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full st (n * K) (replace_Znth ((i * K) + j) (Znth (((i * K) + j) - 1) st_l 0) st_l :: (int list)))
  ** (IntArray.full arr n l)) |-- (  EX st_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j < K)\<rceil>\<^sub>p &&
  \<lceil>(half = (Power2 (j - 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(len = (Power2 j :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(STBuiltBeforeLevel l st_l_2 K n j)\<rceil>\<^sub>p &&
  \<lceil>(STLevelPrefix l st_l_2 K n j (i + 1))\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l_2)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) >= (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(STLevelPrefix l (replace_Znth ((i * K) + j) (Znth (((i * K) + j) - 1) st_l 0) st_l :: (int list)) K n j (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(STBuiltBeforeLevel l (replace_Znth ((i * K) + j) (Znth (((i * K) + j) - 1) st_l 0) st_l :: (int list)) K n j)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation build_entail_wit_9_1_split_goal_1 :: "bool" where
  "build_entail_wit_9_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) >= (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      (STLevelPrefix l (replace_Znth ((i * K) + j) (Znth (((i * K) + j) - 1) st_l 0) st_l :: (int list)) K n j (i + 1))))"

abbreviation build_entail_wit_9_1_split_goal_2 :: "bool" where
  "build_entail_wit_9_1_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) >= (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      (STBuiltBeforeLevel l (replace_Znth ((i * K) + j) (Znth (((i * K) + j) - 1) st_l 0) st_l :: (int list)) K n j)))"

abbreviation build_entail_wit_9_1_split_goal_3 :: "bool" where
  "build_entail_wit_9_1_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) >= (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((i + 1) <= n)))"

abbreviation build_entail_wit_9_2 :: "bool" where
  "build_entail_wit_9_2 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) < (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full st (n * K) (replace_Znth ((i * K) + j) (Znth ((((i + half) * K) + j) - 1) st_l 0) st_l :: (int list)))
  ** (IntArray.full arr n l)) |-- (  EX st_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j < K)\<rceil>\<^sub>p &&
  \<lceil>(half = (Power2 (j - 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(len = (Power2 j :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(STBuiltBeforeLevel l st_l_2 K n j)\<rceil>\<^sub>p &&
  \<lceil>(STLevelPrefix l st_l_2 K n j (i + 1))\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l_2)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) < (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(STLevelPrefix l (replace_Znth ((i * K) + j) (Znth ((((i + half) * K) + j) - 1) st_l 0) st_l :: (int list)) K n j (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(STBuiltBeforeLevel l (replace_Znth ((i * K) + j) (Znth ((((i + half) * K) + j) - 1) st_l 0) st_l :: (int list)) K n j)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation build_entail_wit_9_2_split_goal_1 :: "bool" where
  "build_entail_wit_9_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) < (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      (STLevelPrefix l (replace_Znth ((i * K) + j) (Znth ((((i + half) * K) + j) - 1) st_l 0) st_l :: (int list)) K n j (i + 1))))"

abbreviation build_entail_wit_9_2_split_goal_2 :: "bool" where
  "build_entail_wit_9_2_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) < (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      (STBuiltBeforeLevel l (replace_Znth ((i * K) + j) (Znth ((((i + half) * K) + j) - 1) st_l 0) st_l :: (int list)) K n j)))"

abbreviation build_entail_wit_9_2_split_goal_3 :: "bool" where
  "build_entail_wit_9_2_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) < (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((i + 1) <= n)))"

abbreviation build_entail_wit_10 :: "bool" where
  "build_entail_wit_10 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  EX st_l_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= K)\<rceil>\<^sub>p &&
  \<lceil>(len = (Power2 ((j + 1) - 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>((len * 2) = (Power2 (j + 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(STBuiltBeforeLevel l st_l_2 K n (j + 1))\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l_2)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(STBuiltBeforeLevel l st_l K n (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((len * 2) = (Power2 (j + 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(len = (Power2 ((j + 1) - 1) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation build_entail_wit_10_split_goal_1 :: "bool" where
  "build_entail_wit_10_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n (j + 1))))"

abbreviation build_entail_wit_10_split_goal_2 :: "bool" where
  "build_entail_wit_10_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((len * 2) = (Power2 (j + 1) :: int))))"

abbreviation build_entail_wit_10_split_goal_3 :: "bool" where
  "build_entail_wit_10_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((i + len) > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      (len = (Power2 ((j + 1) - 1) :: int))))"

abbreviation build_return_wit_1 :: "bool" where
  "build_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int).
      ((j >= K) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  EX st_l_2::(int list).
  \<lceil>(STBuilt l st_l_2 K n)\<rceil>\<^sub>p
  &&  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l_2)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int).
      ((j >= K) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(STBuilt l st_l K n)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation build_return_wit_1_split_goal_1 :: "bool" where
  "build_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (K::int) (st_l::(int list)) (j::int) (half::int) (len::int).
      ((j >= K) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STBuilt l st_l K n)))"

abbreviation build_partial_solve_wit_1 :: "bool" where
  "build_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (idx::int).
      ((idx < (n * K)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= idx) \<longrightarrow>
      (idx <= (n * K)) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(idx < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= idx)\<rceil>\<^sub>p &&
  \<lceil>(idx <= (n * K))\<rceil>\<^sub>p
  &&  ((st + (idx * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i st idx (0::int) (n * K) st_l)
  ** (IntArray.full arr n l)))))"

abbreviation build_partial_solve_wit_2 :: "bool" where
  "build_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= (i * K)) \<longrightarrow>
      ((i * K) < (n * K)) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i * K))\<rceil>\<^sub>p &&
  \<lceil>((i * K) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(STBasePrefix l st_l K n i)\<rceil>\<^sub>p
  &&  ((arr + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i arr i (0::int) n l)
  ** (IntArray.full st (n * K) st_l)))))"

abbreviation build_partial_solve_wit_3 :: "bool" where
  "build_partial_solve_wit_3 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= (i * K)) \<longrightarrow>
      ((i * K) < (n * K)) \<longrightarrow>
      (STBasePrefix l st_l K n i) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i * K))\<rceil>\<^sub>p &&
  \<lceil>((i * K) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(STBasePrefix l st_l K n i)\<rceil>\<^sub>p
  &&  ((st + ((i * K) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i st (i * K) (0::int) (n * K) st_l)
  ** (IntArray.full arr n l)))))"

abbreviation build_partial_solve_wit_4 :: "bool" where
  "build_partial_solve_wit_4 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full arr n l)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j < K)\<rceil>\<^sub>p &&
  \<lceil>(half = (Power2 (j - 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(len = (Power2 j :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + len) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((i * K) + j) - 1))\<rceil>\<^sub>p &&
  \<lceil>((((i * K) + j) - 1) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((((i + half) * K) + j) - 1))\<rceil>\<^sub>p &&
  \<lceil>(((((i + half) * K) + j) - 1) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * K) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * K) + j) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(STBuiltBeforeLevel l st_l K n j)\<rceil>\<^sub>p &&
  \<lceil>(STLevelPrefix l st_l K n j i)\<rceil>\<^sub>p
  &&  ((st + ((((i * K) + j) - 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (((i * K) + j) - 1) st_l 0))
  ** (IntArray.missing_i st (((i * K) + j) - 1) (0::int) (n * K) st_l)
  ** (IntArray.full arr n l)))))"

abbreviation build_partial_solve_wit_5 :: "bool" where
  "build_partial_solve_wit_5 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full st (n * K) st_l)
  ** (IntArray.full arr n l)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j < K)\<rceil>\<^sub>p &&
  \<lceil>(half = (Power2 (j - 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(len = (Power2 j :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + len) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((i * K) + j) - 1))\<rceil>\<^sub>p &&
  \<lceil>((((i * K) + j) - 1) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((((i + half) * K) + j) - 1))\<rceil>\<^sub>p &&
  \<lceil>(((((i + half) * K) + j) - 1) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * K) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * K) + j) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(STBuiltBeforeLevel l st_l K n j)\<rceil>\<^sub>p &&
  \<lceil>(STLevelPrefix l st_l K n j i)\<rceil>\<^sub>p
  &&  ((st + (((((i + half) * K) + j) - 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth ((((i + half) * K) + j) - 1) st_l 0))
  ** (IntArray.missing_i st ((((i + half) * K) + j) - 1) (0::int) (n * K) st_l)
  ** (IntArray.full arr n l)))))"

abbreviation build_partial_solve_wit_6 :: "bool" where
  "build_partial_solve_wit_6 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) >= (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full st (n * K) st_l)
  ** (IntArray.full arr n l)) |-- (  \<lceil>((Znth (((i * K) + j) - 1) st_l 0) >= (Znth ((((i + half) * K) + j) - 1) st_l 0))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j < K)\<rceil>\<^sub>p &&
  \<lceil>(half = (Power2 (j - 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(len = (Power2 j :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + len) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((i * K) + j) - 1))\<rceil>\<^sub>p &&
  \<lceil>((((i * K) + j) - 1) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((((i + half) * K) + j) - 1))\<rceil>\<^sub>p &&
  \<lceil>(((((i + half) * K) + j) - 1) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * K) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * K) + j) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(STBuiltBeforeLevel l st_l K n j)\<rceil>\<^sub>p &&
  \<lceil>(STLevelPrefix l st_l K n j i)\<rceil>\<^sub>p
  &&  ((st + (((i * K) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i st ((i * K) + j) (0::int) (n * K) st_l)
  ** (IntArray.full arr n l)))))"

abbreviation build_partial_solve_wit_7 :: "bool" where
  "build_partial_solve_wit_7 \<equiv>
    (\<forall> (l::(int list)) (arr::int) (n::int) (K::int) (st::int) (st_l::(int list)) (j::int) (half::int) (len::int) (i::int).
      (((Znth (((i * K) + j) - 1) st_l 0) < (Znth ((((i + half) * K) + j) - 1) st_l 0)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j < K) \<longrightarrow>
      (half = (Power2 (j - 1) :: int)) \<longrightarrow>
      (len = (Power2 j :: int)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + len) <= n) \<longrightarrow>
      (0 <= (((i * K) + j) - 1)) \<longrightarrow>
      ((((i * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((((i + half) * K) + j) - 1)) \<longrightarrow>
      (((((i + half) * K) + j) - 1) < (n * K)) \<longrightarrow>
      (0 <= ((i * K) + j)) \<longrightarrow>
      (((i * K) + j) < (n * K)) \<longrightarrow>
      (STBuiltBeforeLevel l st_l K n j) \<longrightarrow>
      (STLevelPrefix l st_l K n j i) \<longrightarrow>
      ((  (IntArray.full st (n * K) st_l)
  ** (IntArray.full arr n l)) |-- (  \<lceil>((Znth (((i * K) + j) - 1) st_l 0) < (Znth ((((i + half) * K) + j) - 1) st_l 0))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j < K)\<rceil>\<^sub>p &&
  \<lceil>(half = (Power2 (j - 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(len = (Power2 j :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + len) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((i * K) + j) - 1))\<rceil>\<^sub>p &&
  \<lceil>((((i * K) + j) - 1) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((((i + half) * K) + j) - 1))\<rceil>\<^sub>p &&
  \<lceil>(((((i + half) * K) + j) - 1) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((i * K) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * K) + j) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(STBuiltBeforeLevel l st_l K n j)\<rceil>\<^sub>p &&
  \<lceil>(STLevelPrefix l st_l K n j i)\<rceil>\<^sub>p
  &&  ((st + (((i * K) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i st ((i * K) + j) (0::int) (n * K) st_l)
  ** (IntArray.full arr n l)))))"

abbreviation query_safety_wit_1 :: "bool" where
  "query_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''len'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(((right - left) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((right - left) + 1))\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_2 :: "bool" where
  "query_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''len'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((right - left) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (right - left))\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_3 :: "bool" where
  "query_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''len'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_4 :: "bool" where
  "query_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''k'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> ((right - left) + 1))
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_5 :: "bool" where
  "query_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''pow'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> ((right - left) + 1))
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_6 :: "bool" where
  "query_safety_wit_6 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      ((n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''pow'') # INT |-> pow)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((pow * 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (pow * 2))\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_7 :: "bool" where
  "query_safety_wit_7 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      ((n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''pow'') # INT |-> pow)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_8 :: "bool" where
  "query_safety_wit_8 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((pow * 2) <= len) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''pow'') # INT |-> pow)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((pow * 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (pow * 2))\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_9 :: "bool" where
  "query_safety_wit_9 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((pow * 2) <= len) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''pow'') # INT |-> pow)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_10 :: "bool" where
  "query_safety_wit_10 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((pow * 2) <= len) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''pow'') # INT |-> (pow * 2))
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_11 :: "bool" where
  "query_safety_wit_11 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((pow * 2) <= len) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''pow'') # INT |-> (pow * 2))
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_12 :: "bool" where
  "query_safety_wit_12 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      ((n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (len < (pow * 2)) \<longrightarrow>
      (0 <= ((left * K) + k)) \<longrightarrow>
      (((left * K) + k) < (n * K)) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k)) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K)) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''pow'') # INT |-> pow)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(((left * K) + k) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((left * K) + k))\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_13 :: "bool" where
  "query_safety_wit_13 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      ((n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (len < (pow * 2)) \<longrightarrow>
      (0 <= ((left * K) + k)) \<longrightarrow>
      (((left * K) + k) < (n * K)) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k)) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K)) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''pow'') # INT |-> pow)
  ** (IntArray.full st (n * K) st_l)) |-- (  \<lceil>((left * K) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (left * K))\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_14 :: "bool" where
  "query_safety_wit_14 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      ((n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (len < (pow * 2)) \<longrightarrow>
      (0 <= ((left * K) + k)) \<longrightarrow>
      (((left * K) + k) < (n * K)) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k)) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K)) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''b'') # INT |->_)
  ** (IntArray.full st (n * K) st_l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (Znth ((left * K) + k) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''pow'') # INT |-> pow)) |-- (  \<lceil>(((((right - pow) + 1) * K) + k) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((((right - pow) + 1) * K) + k))\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_15 :: "bool" where
  "query_safety_wit_15 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      ((n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (len < (pow * 2)) \<longrightarrow>
      (0 <= ((left * K) + k)) \<longrightarrow>
      (((left * K) + k) < (n * K)) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k)) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K)) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''b'') # INT |->_)
  ** (IntArray.full st (n * K) st_l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (Znth ((left * K) + k) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''pow'') # INT |-> pow)) |-- (  \<lceil>((((right - pow) + 1) * K) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((right - pow) + 1) * K))\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_16 :: "bool" where
  "query_safety_wit_16 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      ((n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (len < (pow * 2)) \<longrightarrow>
      (0 <= ((left * K) + k)) \<longrightarrow>
      (((left * K) + k) < (n * K)) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k)) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K)) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''b'') # INT |->_)
  ** (IntArray.full st (n * K) st_l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (Znth ((left * K) + k) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''pow'') # INT |-> pow)) |-- (  \<lceil>(((right - pow) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((right - pow) + 1))\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_17 :: "bool" where
  "query_safety_wit_17 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      ((n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (len < (pow * 2)) \<longrightarrow>
      (0 <= ((left * K) + k)) \<longrightarrow>
      (((left * K) + k) < (n * K)) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k)) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K)) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''b'') # INT |->_)
  ** (IntArray.full st (n * K) st_l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (Znth ((left * K) + k) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''pow'') # INT |-> pow)) |-- (  \<lceil>((right - pow) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (right - pow))\<rceil>\<^sub>p))))"

abbreviation query_safety_wit_18 :: "bool" where
  "query_safety_wit_18 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      ((n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (len < (pow * 2)) \<longrightarrow>
      (0 <= ((left * K) + k)) \<longrightarrow>
      (((left * K) + k) < (n * K)) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k)) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K)) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''b'') # INT |->_)
  ** (IntArray.full st (n * K) st_l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> (Znth ((left * K) + k) st_l 0))
  ** ((cenv_variable_address qcp_selected_env ''st'') # PTR |-> st)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''K'') # INT |-> K)
  ** ((cenv_variable_address qcp_selected_env ''left'') # INT |-> left)
  ** ((cenv_variable_address qcp_selected_env ''right'') # INT |-> right)
  ** ((cenv_variable_address qcp_selected_env ''len'') # INT |-> len)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''pow'') # INT |-> pow)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation query_entail_wit_1 :: "bool" where
  "query_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(n < (Power2 K :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left <= right)\<rceil>\<^sub>p &&
  \<lceil>(right < n)\<rceil>\<^sub>p &&
  \<lceil>(((right - left) + 1) = ((right - left) + 1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 < K)\<rceil>\<^sub>p &&
  \<lceil>(1 = (Power2 (0::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ((right - left) + 1))\<rceil>\<^sub>p &&
  \<lceil>(STBuilt l st_l K n)\<rceil>\<^sub>p
  &&  (IntArray.full st (n * K) st_l)))))) \<or>
(
(\<forall> (l::(int list)) (st_l::(int list)) (n::int) (K::int) (left::int) (right::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 = (Power2 (0::int) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation query_entail_wit_1_split_goal_1 :: "bool" where
  "query_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (n::int) (K::int) (left::int) (right::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      ((Zlength l) = n) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      (1 = (Power2 (0::int) :: int))))"

abbreviation query_entail_wit_2 :: "bool" where
  "query_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((pow * 2) <= len) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(n < (Power2 K :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left <= right)\<rceil>\<^sub>p &&
  \<lceil>(right < n)\<rceil>\<^sub>p &&
  \<lceil>(len = ((right - left) + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (k + 1))\<rceil>\<^sub>p &&
  \<lceil>((k + 1) < K)\<rceil>\<^sub>p &&
  \<lceil>((pow * 2) = (Power2 (k + 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (pow * 2))\<rceil>\<^sub>p &&
  \<lceil>((pow * 2) <= len)\<rceil>\<^sub>p &&
  \<lceil>(STBuilt l st_l K n)\<rceil>\<^sub>p
  &&  (IntArray.full st (n * K) st_l)))))) \<or>
(
(\<forall> (l::(int list)) (st_l::(int list)) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((pow * 2) <= len) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((pow * 2) = (Power2 (k + 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>((k + 1) < K)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation query_entail_wit_2_split_goal_1 :: "bool" where
  "query_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((pow * 2) <= len) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((pow * 2) = (Power2 (k + 1) :: int))))"

abbreviation query_entail_wit_2_split_goal_2 :: "bool" where
  "query_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((pow * 2) <= len) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((k + 1) < K)))"

abbreviation query_entail_wit_3 :: "bool" where
  "query_entail_wit_3 \<equiv>
    (
(\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((pow * 2) > len) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(n < (Power2 K :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left <= right)\<rceil>\<^sub>p &&
  \<lceil>(right < n)\<rceil>\<^sub>p &&
  \<lceil>(len = ((right - left) + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < K)\<rceil>\<^sub>p &&
  \<lceil>(pow = (Power2 k :: int))\<rceil>\<^sub>p &&
  \<lceil>(1 <= pow)\<rceil>\<^sub>p &&
  \<lceil>(pow <= len)\<rceil>\<^sub>p &&
  \<lceil>(len < (pow * 2))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * K) + k))\<rceil>\<^sub>p &&
  \<lceil>(((left * K) + k) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((((right - pow) + 1) * K) + k))\<rceil>\<^sub>p &&
  \<lceil>(((((right - pow) + 1) * K) + k) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(STBuilt l st_l K n)\<rceil>\<^sub>p
  &&  (IntArray.full st (n * K) st_l)))))) \<or>
(
(\<forall> (l::(int list)) (st_l::(int list)) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((pow * 2) > len) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((((right - pow) + 1) * K) + k) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((((right - pow) + 1) * K) + k))\<rceil>\<^sub>p &&
  \<lceil>(((left * K) + k) < (n * K))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation query_entail_wit_3_split_goal_1 :: "bool" where
  "query_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((pow * 2) > len) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K))))"

abbreviation query_entail_wit_3_split_goal_2 :: "bool" where
  "query_entail_wit_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((pow * 2) > len) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k))))"

abbreviation query_entail_wit_3_split_goal_3 :: "bool" where
  "query_entail_wit_3_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((pow * 2) > len) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      (((left * K) + k) < (n * K))))"

abbreviation query_return_wit_1 :: "bool" where
  "query_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((Znth ((left * K) + k) st_l 0) < (Znth ((((right - pow) + 1) * K) + k) st_l 0)) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (len < (pow * 2)) \<longrightarrow>
      (0 <= ((left * K) + k)) \<longrightarrow>
      (((left * K) + k) < (n * K)) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k)) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K)) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(RangeMaxValue l left (right + 1) (Znth ((((right - pow) + 1) * K) + k) st_l 0))\<rceil>\<^sub>p
  &&  (IntArray.full st (n * K) st_l)))))) \<or>
(
(\<forall> (l::(int list)) (st_l::(int list)) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((Znth ((left * K) + k) st_l 0) < (Znth ((((right - pow) + 1) * K) + k) st_l 0)) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (len < (pow * 2)) \<longrightarrow>
      (0 <= ((left * K) + k)) \<longrightarrow>
      (((left * K) + k) < (n * K)) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k)) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K)) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(RangeMaxValue l left (right + 1) (Znth ((((right - pow) + 1) * K) + k) st_l 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation query_return_wit_1_split_goal_1 :: "bool" where
  "query_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((Znth ((left * K) + k) st_l 0) < (Znth ((((right - pow) + 1) * K) + k) st_l 0)) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (len < (pow * 2)) \<longrightarrow>
      (0 <= ((left * K) + k)) \<longrightarrow>
      (((left * K) + k) < (n * K)) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k)) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K)) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      (RangeMaxValue l left (right + 1) (Znth ((((right - pow) + 1) * K) + k) st_l 0))))"

abbreviation query_return_wit_2 :: "bool" where
  "query_return_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((Znth ((left * K) + k) st_l 0) >= (Znth ((((right - pow) + 1) * K) + k) st_l 0)) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (len < (pow * 2)) \<longrightarrow>
      (0 <= ((left * K) + k)) \<longrightarrow>
      (((left * K) + k) < (n * K)) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k)) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K)) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(RangeMaxValue l left (right + 1) (Znth ((left * K) + k) st_l 0))\<rceil>\<^sub>p
  &&  (IntArray.full st (n * K) st_l)))))) \<or>
(
(\<forall> (l::(int list)) (st_l::(int list)) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((Znth ((left * K) + k) st_l 0) >= (Znth ((((right - pow) + 1) * K) + k) st_l 0)) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (len < (pow * 2)) \<longrightarrow>
      (0 <= ((left * K) + k)) \<longrightarrow>
      (((left * K) + k) < (n * K)) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k)) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K)) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(RangeMaxValue l left (right + 1) (Znth ((left * K) + k) st_l 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation query_return_wit_2_split_goal_1 :: "bool" where
  "query_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      (((Znth ((left * K) + k) st_l 0) >= (Znth ((((right - pow) + 1) * K) + k) st_l 0)) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (len < (pow * 2)) \<longrightarrow>
      (0 <= ((left * K) + k)) \<longrightarrow>
      (((left * K) + k) < (n * K)) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k)) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K)) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      (RangeMaxValue l left (right + 1) (Znth ((left * K) + k) st_l 0))))"

abbreviation query_partial_solve_wit_1 :: "bool" where
  "query_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      ((n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (len < (pow * 2)) \<longrightarrow>
      (0 <= ((left * K) + k)) \<longrightarrow>
      (((left * K) + k) < (n * K)) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k)) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K)) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(n < (Power2 K :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left <= right)\<rceil>\<^sub>p &&
  \<lceil>(right < n)\<rceil>\<^sub>p &&
  \<lceil>(len = ((right - left) + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < K)\<rceil>\<^sub>p &&
  \<lceil>(pow = (Power2 k :: int))\<rceil>\<^sub>p &&
  \<lceil>(1 <= pow)\<rceil>\<^sub>p &&
  \<lceil>(pow <= len)\<rceil>\<^sub>p &&
  \<lceil>(len < (pow * 2))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * K) + k))\<rceil>\<^sub>p &&
  \<lceil>(((left * K) + k) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((((right - pow) + 1) * K) + k))\<rceil>\<^sub>p &&
  \<lceil>(((((right - pow) + 1) * K) + k) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(STBuilt l st_l K n)\<rceil>\<^sub>p
  &&  ((st + (((left * K) + k) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth ((left * K) + k) st_l 0))
  ** (IntArray.missing_i st ((left * K) + k) (0::int) (n * K) st_l)))))"

abbreviation query_partial_solve_wit_2 :: "bool" where
  "query_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (st_l::(int list)) (st::int) (n::int) (K::int) (left::int) (right::int) (len::int) (k::int) (pow::int).
      ((n <= 100000) \<longrightarrow>
      (1 <= K) \<longrightarrow>
      (K <= 30) \<longrightarrow>
      ((n * K) <= 1000000) \<longrightarrow>
      (n < (Power2 K :: int)) \<longrightarrow>
      (0 <= left) \<longrightarrow>
      (left <= right) \<longrightarrow>
      (right < n) \<longrightarrow>
      (len = ((right - left) + 1)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < K) \<longrightarrow>
      (pow = (Power2 k :: int)) \<longrightarrow>
      (1 <= pow) \<longrightarrow>
      (pow <= len) \<longrightarrow>
      (len < (pow * 2)) \<longrightarrow>
      (0 <= ((left * K) + k)) \<longrightarrow>
      (((left * K) + k) < (n * K)) \<longrightarrow>
      (0 <= ((((right - pow) + 1) * K) + k)) \<longrightarrow>
      (((((right - pow) + 1) * K) + k) < (n * K)) \<longrightarrow>
      (STBuilt l st_l K n) \<longrightarrow>
      ((  (IntArray.full st (n * K) st_l)) |-- (  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= K)\<rceil>\<^sub>p &&
  \<lceil>(K <= 30)\<rceil>\<^sub>p &&
  \<lceil>((n * K) <= 1000000)\<rceil>\<^sub>p &&
  \<lceil>(n < (Power2 K :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= left)\<rceil>\<^sub>p &&
  \<lceil>(left <= right)\<rceil>\<^sub>p &&
  \<lceil>(right < n)\<rceil>\<^sub>p &&
  \<lceil>(len = ((right - left) + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < K)\<rceil>\<^sub>p &&
  \<lceil>(pow = (Power2 k :: int))\<rceil>\<^sub>p &&
  \<lceil>(1 <= pow)\<rceil>\<^sub>p &&
  \<lceil>(pow <= len)\<rceil>\<^sub>p &&
  \<lceil>(len < (pow * 2))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((left * K) + k))\<rceil>\<^sub>p &&
  \<lceil>(((left * K) + k) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((((right - pow) + 1) * K) + k))\<rceil>\<^sub>p &&
  \<lceil>(((((right - pow) + 1) * K) + k) < (n * K))\<rceil>\<^sub>p &&
  \<lceil>(STBuilt l st_l K n)\<rceil>\<^sub>p
  &&  ((st + (((((right - pow) + 1) * K) + k) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth ((((right - pow) + 1) * K) + k) st_l 0))
  ** (IntArray.missing_i st ((((right - pow) + 1) * K) + k) (0::int) (n * K) st_l)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["RangeMaxValue", "Zlength", "IntArray.missing_i", "STBuilt", "STLevelPrefix", "STBuiltBeforeLevel", "STBasePrefix", "replace_Znth", "IntArray.full", "(>=)", "(<=)", "List.list_all", "Power2"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + rmq_goal_Operations 
+
  assumes proof_of_build_safety_wit_1: "build_safety_wit_1"
  and proof_of_build_safety_wit_2: "build_safety_wit_2"
  and proof_of_build_safety_wit_3: "build_safety_wit_3"
  and proof_of_build_safety_wit_4: "build_safety_wit_4"
  and proof_of_build_safety_wit_5: "build_safety_wit_5"
  and proof_of_build_safety_wit_6: "build_safety_wit_6"
  and proof_of_build_safety_wit_7: "build_safety_wit_7"
  and proof_of_build_safety_wit_8: "build_safety_wit_8"
  and proof_of_build_safety_wit_9: "build_safety_wit_9"
  and proof_of_build_safety_wit_10: "build_safety_wit_10"
  and proof_of_build_safety_wit_11: "build_safety_wit_11"
  and proof_of_build_safety_wit_12: "build_safety_wit_12"
  and proof_of_build_safety_wit_13: "build_safety_wit_13"
  and proof_of_build_safety_wit_14: "build_safety_wit_14"
  and proof_of_build_safety_wit_15: "build_safety_wit_15"
  and proof_of_build_safety_wit_16: "build_safety_wit_16"
  and proof_of_build_safety_wit_17: "build_safety_wit_17"
  and proof_of_build_safety_wit_18: "build_safety_wit_18"
  and proof_of_build_safety_wit_19: "build_safety_wit_19"
  and proof_of_build_safety_wit_20: "build_safety_wit_20"
  and proof_of_build_safety_wit_21: "build_safety_wit_21"
  and proof_of_build_safety_wit_22: "build_safety_wit_22"
  and proof_of_build_safety_wit_23: "build_safety_wit_23"
  and proof_of_build_safety_wit_24: "build_safety_wit_24"
  and proof_of_build_safety_wit_25: "build_safety_wit_25"
  and proof_of_build_safety_wit_26: "build_safety_wit_26"
  and proof_of_build_safety_wit_27: "build_safety_wit_27"
  and proof_of_build_safety_wit_28: "build_safety_wit_28"
  and proof_of_build_safety_wit_29: "build_safety_wit_29"
  and proof_of_build_safety_wit_30: "build_safety_wit_30"
  and proof_of_build_safety_wit_31: "build_safety_wit_31"
  and proof_of_build_safety_wit_32: "build_safety_wit_32"
  and proof_of_build_safety_wit_33: "build_safety_wit_33"
  and proof_of_build_safety_wit_34: "build_safety_wit_34"
  and proof_of_build_safety_wit_35: "build_safety_wit_35"
  and proof_of_build_entail_wit_1: "build_entail_wit_1"
  and proof_of_build_entail_wit_2: "build_entail_wit_2"
  and proof_of_build_entail_wit_3: "build_entail_wit_3"
  and proof_of_build_entail_wit_4: "build_entail_wit_4"
  and proof_of_build_entail_wit_5: "build_entail_wit_5"
  and proof_of_build_entail_wit_6: "build_entail_wit_6"
  and proof_of_build_entail_wit_7: "build_entail_wit_7"
  and proof_of_build_entail_wit_8: "build_entail_wit_8"
  and proof_of_build_entail_wit_9_1: "build_entail_wit_9_1"
  and proof_of_build_entail_wit_9_2: "build_entail_wit_9_2"
  and proof_of_build_entail_wit_10: "build_entail_wit_10"
  and proof_of_build_return_wit_1: "build_return_wit_1"
  and proof_of_build_partial_solve_wit_1: "build_partial_solve_wit_1"
  and proof_of_build_partial_solve_wit_2: "build_partial_solve_wit_2"
  and proof_of_build_partial_solve_wit_3: "build_partial_solve_wit_3"
  and proof_of_build_partial_solve_wit_4: "build_partial_solve_wit_4"
  and proof_of_build_partial_solve_wit_5: "build_partial_solve_wit_5"
  and proof_of_build_partial_solve_wit_6: "build_partial_solve_wit_6"
  and proof_of_build_partial_solve_wit_7: "build_partial_solve_wit_7"
  and proof_of_query_safety_wit_1: "query_safety_wit_1"
  and proof_of_query_safety_wit_2: "query_safety_wit_2"
  and proof_of_query_safety_wit_3: "query_safety_wit_3"
  and proof_of_query_safety_wit_4: "query_safety_wit_4"
  and proof_of_query_safety_wit_5: "query_safety_wit_5"
  and proof_of_query_safety_wit_6: "query_safety_wit_6"
  and proof_of_query_safety_wit_7: "query_safety_wit_7"
  and proof_of_query_safety_wit_8: "query_safety_wit_8"
  and proof_of_query_safety_wit_9: "query_safety_wit_9"
  and proof_of_query_safety_wit_10: "query_safety_wit_10"
  and proof_of_query_safety_wit_11: "query_safety_wit_11"
  and proof_of_query_safety_wit_12: "query_safety_wit_12"
  and proof_of_query_safety_wit_13: "query_safety_wit_13"
  and proof_of_query_safety_wit_14: "query_safety_wit_14"
  and proof_of_query_safety_wit_15: "query_safety_wit_15"
  and proof_of_query_safety_wit_16: "query_safety_wit_16"
  and proof_of_query_safety_wit_17: "query_safety_wit_17"
  and proof_of_query_safety_wit_18: "query_safety_wit_18"
  and proof_of_query_entail_wit_1: "query_entail_wit_1"
  and proof_of_query_entail_wit_2: "query_entail_wit_2"
  and proof_of_query_entail_wit_3: "query_entail_wit_3"
  and proof_of_query_return_wit_1: "query_return_wit_1"
  and proof_of_query_return_wit_2: "query_return_wit_2"
  and proof_of_query_partial_solve_wit_1: "query_partial_solve_wit_1"
  and proof_of_query_partial_solve_wit_2: "query_partial_solve_wit_2"

end
