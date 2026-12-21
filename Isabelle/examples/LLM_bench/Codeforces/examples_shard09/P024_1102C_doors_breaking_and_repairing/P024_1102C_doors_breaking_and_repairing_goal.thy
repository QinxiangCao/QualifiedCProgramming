theory P024_1102C_doors_breaking_and_repairing_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P024_1102C_doors_breaking_and_repairing_lib"
begin

named_theorems P024_1102C_doors_breaking_and_repairing_goal_vc_proofs "Primary VC proofs"

locale P024_1102C_doors_breaking_and_repairing_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int).
      ((x <= y) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i durability 0)) & ((Znth i durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''cnt'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)
  ** (IntArray.full a n durability)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int).
      ((x <= y) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i durability 0)) & ((Znth i durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)
  ** (IntArray.full a n durability)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      (((Znth i durability 0) <= x) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n durability)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)) |-- (  \<lceil>((cnt + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (cnt + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      (((Znth i durability 0) <= x) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n durability)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      ((i >= n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.full a n durability)) |-- (  \<lceil>(((cnt + 1) ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      ((i >= n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.full a n durability)) |-- (  \<lceil>((cnt + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (cnt + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      ((i >= n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.full a n durability)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      ((i >= n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)
  ** (IntArray.full a n durability)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      (((Znth i durability 0) <= x) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n durability)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> (cnt + 1))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      (((Znth i durability 0) <= x) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n durability)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> (cnt + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      (((Znth i durability 0) > x) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n durability)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      (((Znth i durability 0) > x) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n durability)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int).
      ((x <= y) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i durability 0)) & ((Znth i durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      ((  (IntArray.full a n durability)) |-- (  \<lceil>(1 <= x)\<rceil>\<^sub>p &&
  \<lceil>(x <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= y)\<rceil>\<^sub>p &&
  \<lceil>(y <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength durability))\<rceil>\<^sub>p &&
  \<lceil>(x <= y)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 = (WeakDoorCount x (sublist (0::int) (0::int) durability :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n durability)))))) \<or>
(
(\<forall> (durability::(int list)) (n::int) (x::int) (y::int).
      ((x <= y) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i_id476::int. (((0 <= i_id476) & (i_id476 < n)) \<longrightarrow> ((1 <= (Znth i_id476 durability 0)) & ((Znth i_id476 durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (WeakDoorCount x (sublist (0::int) (0::int) durability :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (durability::(int list)) (n::int) (x::int) (y::int).
      ((x <= y) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i durability 0)) & ((Znth i durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (0 = (WeakDoorCount x (sublist (0::int) (0::int) durability :: (int list)) :: int))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      (((Znth i durability 0) <= x) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n durability)) |-- (  \<lceil>(1 <= x)\<rceil>\<^sub>p &&
  \<lceil>(x <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= y)\<rceil>\<^sub>p &&
  \<lceil>(y <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id479::int. (((0 <= j_id479) & (j_id479 < n)) \<longrightarrow> ((1 <= (Znth j_id479 durability 0)) & ((Znth j_id479 durability 0) <= 100000))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength durability))\<rceil>\<^sub>p &&
  \<lceil>(x <= y)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (cnt + 1))\<rceil>\<^sub>p &&
  \<lceil>((cnt + 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((cnt + 1) = (WeakDoorCount x (sublist (0::int) (i + 1) durability :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n durability)))))) \<or>
(
(\<forall> (durability::(int list)) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      (((Znth i durability 0) <= x) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j_id480::int. (((0 <= j_id480) & (j_id480 < n)) \<longrightarrow> ((1 <= (Znth j_id480 durability 0)) & ((Znth j_id480 durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((cnt + 1) = (WeakDoorCount x (sublist (0::int) (i + 1) durability :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_1_split_goal_1 :: "bool" where
  "solver_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (durability::(int list)) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      (((Znth i durability 0) <= x) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((cnt + 1) = (WeakDoorCount x (sublist (0::int) (i + 1) durability :: (int list)) :: int))))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      (((Znth i durability 0) > x) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n durability)) |-- (  \<lceil>(1 <= x)\<rceil>\<^sub>p &&
  \<lceil>(x <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= y)\<rceil>\<^sub>p &&
  \<lceil>(y <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id483::int. (((0 <= j_id483) & (j_id483 < n)) \<longrightarrow> ((1 <= (Znth j_id483 durability 0)) & ((Znth j_id483 durability 0) <= 100000))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength durability))\<rceil>\<^sub>p &&
  \<lceil>(x <= y)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= cnt)\<rceil>\<^sub>p &&
  \<lceil>(cnt <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(cnt = (WeakDoorCount x (sublist (0::int) (i + 1) durability :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n durability)))))) \<or>
(
(\<forall> (durability::(int list)) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      (((Znth i durability 0) > x) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j_id484::int. (((0 <= j_id484) & (j_id484 < n)) \<longrightarrow> ((1 <= (Znth j_id484 durability 0)) & ((Znth j_id484 durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(cnt = (WeakDoorCount x (sublist (0::int) (i + 1) durability :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (durability::(int list)) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      (((Znth i durability 0) > x) \<longrightarrow>
      (i < n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) (i + 1) durability :: (int list)) :: int))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      ((i >= n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n durability)) |-- (  \<lceil>(Spec x y durability ((cnt + 1) \<div> 2))\<rceil>\<^sub>p
  &&  (IntArray.full a n durability)))))) \<or>
(
(\<forall> (durability::(int list)) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      ((i >= n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j_id487::int. (((0 <= j_id487) & (j_id487 < n)) \<longrightarrow> ((1 <= (Znth j_id487 durability 0)) & ((Znth j_id487 durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec x y durability ((cnt + 1) \<div> 2))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (durability::(int list)) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      ((i >= n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      (Spec x y durability ((cnt + 1) \<div> 2))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int).
      ((x > y) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i durability 0)) & ((Znth i durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      ((  (IntArray.full a n durability)) |-- (  \<lceil>(Spec x y durability n)\<rceil>\<^sub>p
  &&  (IntArray.full a n durability)))))) \<or>
(
(\<forall> (durability::(int list)) (n::int) (x::int) (y::int).
      ((x > y) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i_id490::int. (((0 <= i_id490) & (i_id490 < n)) \<longrightarrow> ((1 <= (Znth i_id490 durability 0)) & ((Znth i_id490 durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec x y durability n)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (durability::(int list)) (n::int) (x::int) (y::int).
      ((x > y) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i durability 0)) & ((Znth i durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (Spec x y durability n)))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (durability::(int list)) (a::int) (n::int) (x::int) (y::int) (i::int) (cnt::int).
      ((i < n) \<longrightarrow>
      (1 <= x) \<longrightarrow>
      (x <= 100000) \<longrightarrow>
      (1 <= y) \<longrightarrow>
      (y <= 100000) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((1 <= (Znth j durability 0)) & ((Znth j durability 0) <= 100000)))) \<longrightarrow>
      (n = (Zlength durability)) \<longrightarrow>
      (x <= y) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= i) \<longrightarrow>
      (cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n durability)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= x)\<rceil>\<^sub>p &&
  \<lceil>(x <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= y)\<rceil>\<^sub>p &&
  \<lceil>(y <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id493::int. (((0 <= j_id493) & (j_id493 < n)) \<longrightarrow> ((1 <= (Znth j_id493 durability 0)) & ((Znth j_id493 durability 0) <= 100000))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength durability))\<rceil>\<^sub>p &&
  \<lceil>(x <= y)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= cnt)\<rceil>\<^sub>p &&
  \<lceil>(cnt <= i)\<rceil>\<^sub>p &&
  \<lceil>(cnt = (WeakDoorCount x (sublist (0::int) i durability :: (int list)) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i durability 0))
  ** (IntArray.missing_i a i (0::int) n durability)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "Spec", "sublist", "WeakDoorCount", "IntArray.full", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P024_1102C_doors_breaking_and_repairing_goal_Operations 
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
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"

end
