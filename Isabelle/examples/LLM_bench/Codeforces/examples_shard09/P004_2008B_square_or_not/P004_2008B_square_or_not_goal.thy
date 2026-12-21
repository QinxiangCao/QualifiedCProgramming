theory P004_2008B_square_or_not_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P004_2008B_square_or_not_lib"
begin

named_theorems P004_2008B_square_or_not_goal_vc_proofs "Primary VC proofs"

locale P004_2008B_square_or_not_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int).
      ((2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i bits 0) = 48) | ((Znth i bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''r'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(((r + 1) * (r + 1)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((r + 1) * (r + 1)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((r + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (r + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((r + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (r + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((((r + 1) * (r + 1)) <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((r + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (r + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((((r + 1) * (r + 1)) <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((r * r) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (r * r))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      (((r * r) ~= n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      (((r * r) = n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int).
      ((i < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id526::int. (((0 <= y_id526) & (y_id526 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id526 = 0)) | (y_id526 = (r - 1))) & ((Znth ((i * r) + y_id526) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id526 ~= 0)) & (y_id526 ~= (r - 1))) & ((Znth ((i * r) + y_id526) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''border'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id530::int. (((0 <= y_id530) & (y_id530 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id530 = 0)) | (y_id530 = (r - 1))) & ((Znth ((i * r) + y_id530) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id530 ~= 0)) & (y_id530 ~= (r - 1))) & ((Znth ((i * r) + y_id530) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''border'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((r - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (r - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_15 :: "bool" where
  "solver_safety_wit_15 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id534::int. (((0 <= y_id534) & (y_id534 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id534 = 0)) | (y_id534 = (r - 1))) & ((Znth ((i * r) + y_id534) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id534 ~= 0)) & (y_id534 ~= (r - 1))) & ((Znth ((i * r) + y_id534) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''border'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16 :: "bool" where
  "solver_safety_wit_16 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id538::int. (((0 <= y_id538) & (y_id538 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id538 = 0)) | (y_id538 = (r - 1))) & ((Znth ((i * r) + y_id538) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id538 ~= 0)) & (y_id538 ~= (r - 1))) & ((Znth ((i * r) + y_id538) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''border'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_17 :: "bool" where
  "solver_safety_wit_17 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id542::int. (((0 <= y_id542) & (y_id542 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id542 = 0)) | (y_id542 = (r - 1))) & ((Znth ((i * r) + y_id542) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id542 ~= 0)) & (y_id542 ~= (r - 1))) & ((Znth ((i * r) + y_id542) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''border'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((r - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (r - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_18 :: "bool" where
  "solver_safety_wit_18 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id546::int. (((0 <= y_id546) & (y_id546 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id546 = 0)) | (y_id546 = (r - 1))) & ((Znth ((i * r) + y_id546) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id546 ~= 0)) & (y_id546 ~= (r - 1))) & ((Znth ((i * r) + y_id546) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''border'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_19 :: "bool" where
  "solver_safety_wit_19 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id550::int. (((0 <= y_id550) & (y_id550 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id550 = 0)) | (y_id550 = (r - 1))) & ((Znth ((i * r) + y_id550) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id550 ~= 0)) & (y_id550 ~= (r - 1))) & ((Znth ((i * r) + y_id550) bits 0) = 48))))) \<longrightarrow>
      ((  (undef_store_char (cenv_variable_address qcp_selected_env ''want''))
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(49 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 49)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_20 :: "bool" where
  "solver_safety_wit_20 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id554::int. (((0 <= y_id554) & (y_id554 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id554 = 0)) | (y_id554 = (r - 1))) & ((Znth ((i * r) + y_id554) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id554 ~= 0)) & (y_id554 ~= (r - 1))) & ((Znth ((i * r) + y_id554) bits 0) = 48))))) \<longrightarrow>
      ((  (undef_store_char (cenv_variable_address qcp_selected_env ''want''))
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(49 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 49)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_21 :: "bool" where
  "solver_safety_wit_21 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id558::int. (((0 <= y_id558) & (y_id558 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id558 = 0)) | (y_id558 = (r - 1))) & ((Znth ((i * r) + y_id558) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id558 ~= 0)) & (y_id558 ~= (r - 1))) & ((Znth ((i * r) + y_id558) bits 0) = 48))))) \<longrightarrow>
      ((  (undef_store_char (cenv_variable_address qcp_selected_env ''want''))
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(49 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 49)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_22 :: "bool" where
  "solver_safety_wit_22 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id562::int. (((0 <= y_id562) & (y_id562 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id562 = 0)) | (y_id562 = (r - 1))) & ((Znth ((i * r) + y_id562) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id562 ~= 0)) & (y_id562 ~= (r - 1))) & ((Znth ((i * r) + y_id562) bits 0) = 48))))) \<longrightarrow>
      ((  (undef_store_char (cenv_variable_address qcp_selected_env ''want''))
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(49 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 49)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_23 :: "bool" where
  "solver_safety_wit_23 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id566::int. (((0 <= y_id566) & (y_id566 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id566 = 0)) | (y_id566 = (r - 1))) & ((Znth ((i * r) + y_id566) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id566 ~= 0)) & (y_id566 ~= (r - 1))) & ((Znth ((i * r) + y_id566) bits 0) = 48))))) \<longrightarrow>
      ((  (undef_store_char (cenv_variable_address qcp_selected_env ''want''))
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(48 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 48)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_24 :: "bool" where
  "solver_safety_wit_24 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id570::int. (((0 <= y_id570) & (y_id570 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id570 = 0)) | (y_id570 = (r - 1))) & ((Znth ((i * r) + y_id570) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id570 ~= 0)) & (y_id570 ~= (r - 1))) & ((Znth ((i * r) + y_id570) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 48)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(((i * r) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i * r) + j))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_25 :: "bool" where
  "solver_safety_wit_25 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id574::int. (((0 <= y_id574) & (y_id574 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id574 = 0)) | (y_id574 = (r - 1))) & ((Znth ((i * r) + y_id574) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id574 ~= 0)) & (y_id574 ~= (r - 1))) & ((Znth ((i * r) + y_id574) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(((i * r) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i * r) + j))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_26 :: "bool" where
  "solver_safety_wit_26 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id578::int. (((0 <= y_id578) & (y_id578 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id578 = 0)) | (y_id578 = (r - 1))) & ((Znth ((i * r) + y_id578) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id578 ~= 0)) & (y_id578 ~= (r - 1))) & ((Znth ((i * r) + y_id578) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(((i * r) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i * r) + j))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_27 :: "bool" where
  "solver_safety_wit_27 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id582::int. (((0 <= y_id582) & (y_id582 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id582 = 0)) | (y_id582 = (r - 1))) & ((Znth ((i * r) + y_id582) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id582 ~= 0)) & (y_id582 ~= (r - 1))) & ((Znth ((i * r) + y_id582) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(((i * r) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i * r) + j))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_28 :: "bool" where
  "solver_safety_wit_28 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id586::int. (((0 <= y_id586) & (y_id586 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id586 = 0)) | (y_id586 = (r - 1))) & ((Znth ((i * r) + y_id586) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id586 ~= 0)) & (y_id586 ~= (r - 1))) & ((Znth ((i * r) + y_id586) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(((i * r) + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((i * r) + j))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_29 :: "bool" where
  "solver_safety_wit_29 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id590::int. (((0 <= y_id590) & (y_id590 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id590 = 0)) | (y_id590 = (r - 1))) & ((Znth ((i * r) + y_id590) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id590 ~= 0)) & (y_id590 ~= (r - 1))) & ((Znth ((i * r) + y_id590) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 48)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((i * r) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * r))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_30 :: "bool" where
  "solver_safety_wit_30 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id594::int. (((0 <= y_id594) & (y_id594 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id594 = 0)) | (y_id594 = (r - 1))) & ((Znth ((i * r) + y_id594) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id594 ~= 0)) & (y_id594 ~= (r - 1))) & ((Znth ((i * r) + y_id594) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((i * r) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * r))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_31 :: "bool" where
  "solver_safety_wit_31 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id598::int. (((0 <= y_id598) & (y_id598 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id598 = 0)) | (y_id598 = (r - 1))) & ((Znth ((i * r) + y_id598) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id598 ~= 0)) & (y_id598 ~= (r - 1))) & ((Znth ((i * r) + y_id598) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((i * r) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * r))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_32 :: "bool" where
  "solver_safety_wit_32 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id602::int. (((0 <= y_id602) & (y_id602 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id602 = 0)) | (y_id602 = (r - 1))) & ((Znth ((i * r) + y_id602) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id602 ~= 0)) & (y_id602 ~= (r - 1))) & ((Znth ((i * r) + y_id602) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((i * r) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * r))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_33 :: "bool" where
  "solver_safety_wit_33 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id606::int. (((0 <= y_id606) & (y_id606 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id606 = 0)) | (y_id606 = (r - 1))) & ((Znth ((i * r) + y_id606) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id606 ~= 0)) & (y_id606 ~= (r - 1))) & ((Znth ((i * r) + y_id606) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((i * r) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * r))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_34 :: "bool" where
  "solver_safety_wit_34 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id610::int. (((0 <= y_id610) & (y_id610 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id610 = 0)) | (y_id610 = (r - 1))) & ((Znth ((i * r) + y_id610) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id610 ~= 0)) & (y_id610 ~= (r - 1))) & ((Znth ((i * r) + y_id610) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_35 :: "bool" where
  "solver_safety_wit_35 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id614::int. (((0 <= y_id614) & (y_id614 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id614 = 0)) | (y_id614 = (r - 1))) & ((Znth ((i * r) + y_id614) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id614 ~= 0)) & (y_id614 ~= (r - 1))) & ((Znth ((i * r) + y_id614) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_36 :: "bool" where
  "solver_safety_wit_36 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id618::int. (((0 <= y_id618) & (y_id618 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id618 = 0)) | (y_id618 = (r - 1))) & ((Znth ((i * r) + y_id618) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id618 ~= 0)) & (y_id618 ~= (r - 1))) & ((Znth ((i * r) + y_id618) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_37 :: "bool" where
  "solver_safety_wit_37 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id622::int. (((0 <= y_id622) & (y_id622 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id622 = 0)) | (y_id622 = (r - 1))) & ((Znth ((i * r) + y_id622) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id622 ~= 0)) & (y_id622 ~= (r - 1))) & ((Znth ((i * r) + y_id622) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_38 :: "bool" where
  "solver_safety_wit_38 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 48) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id626::int. (((0 <= y_id626) & (y_id626 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id626 = 0)) | (y_id626 = (r - 1))) & ((Znth ((i * r) + y_id626) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id626 ~= 0)) & (y_id626 ~= (r - 1))) & ((Znth ((i * r) + y_id626) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 48)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_39 :: "bool" where
  "solver_safety_wit_39 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id630::int. (((0 <= y_id630) & (y_id630 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id630 = 0)) | (y_id630 = (r - 1))) & ((Znth ((i * r) + y_id630) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id630 ~= 0)) & (y_id630 ~= (r - 1))) & ((Znth ((i * r) + y_id630) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full s n bits)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_40 :: "bool" where
  "solver_safety_wit_40 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id634::int. (((0 <= y_id634) & (y_id634 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id634 = 0)) | (y_id634 = (r - 1))) & ((Znth ((i * r) + y_id634) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id634 ~= 0)) & (y_id634 ~= (r - 1))) & ((Znth ((i * r) + y_id634) bits 0) = 48))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_41 :: "bool" where
  "solver_safety_wit_41 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id638::int. (((0 <= y_id638) & (y_id638 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id638 = 0)) | (y_id638 = (r - 1))) & ((Znth ((i * r) + y_id638) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id638 ~= 0)) & (y_id638 ~= (r - 1))) & ((Znth ((i * r) + y_id638) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_42 :: "bool" where
  "solver_safety_wit_42 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id642::int. (((0 <= y_id642) & (y_id642 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id642 = 0)) | (y_id642 = (r - 1))) & ((Znth ((i * r) + y_id642) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id642 ~= 0)) & (y_id642 ~= (r - 1))) & ((Znth ((i * r) + y_id642) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_43 :: "bool" where
  "solver_safety_wit_43 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id646::int. (((0 <= y_id646) & (y_id646 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id646 = 0)) | (y_id646 = (r - 1))) & ((Znth ((i * r) + y_id646) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id646 ~= 0)) & (y_id646 ~= (r - 1))) & ((Znth ((i * r) + y_id646) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_44 :: "bool" where
  "solver_safety_wit_44 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id650::int. (((0 <= y_id650) & (y_id650 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id650 = 0)) | (y_id650 = (r - 1))) & ((Znth ((i * r) + y_id650) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id650 ~= 0)) & (y_id650 ~= (r - 1))) & ((Znth ((i * r) + y_id650) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_45 :: "bool" where
  "solver_safety_wit_45 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id654::int. (((0 <= y_id654) & (y_id654 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id654 = 0)) | (y_id654 = (r - 1))) & ((Znth ((i * r) + y_id654) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id654 ~= 0)) & (y_id654 ~= (r - 1))) & ((Znth ((i * r) + y_id654) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_46 :: "bool" where
  "solver_safety_wit_46 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id658::int. (((0 <= y_id658) & (y_id658 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id658 = 0)) | (y_id658 = (r - 1))) & ((Znth ((i * r) + y_id658) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id658 ~= 0)) & (y_id658 ~= (r - 1))) & ((Znth ((i * r) + y_id658) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_47 :: "bool" where
  "solver_safety_wit_47 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id662::int. (((0 <= y_id662) & (y_id662 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id662 = 0)) | (y_id662 = (r - 1))) & ((Znth ((i * r) + y_id662) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id662 ~= 0)) & (y_id662 ~= (r - 1))) & ((Znth ((i * r) + y_id662) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_48 :: "bool" where
  "solver_safety_wit_48 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id666::int. (((0 <= y_id666) & (y_id666 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id666 = 0)) | (y_id666 = (r - 1))) & ((Znth ((i * r) + y_id666) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id666 ~= 0)) & (y_id666 ~= (r - 1))) & ((Znth ((i * r) + y_id666) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_49 :: "bool" where
  "solver_safety_wit_49 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 48) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id670::int. (((0 <= y_id670) & (y_id670 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id670 = 0)) | (y_id670 = (r - 1))) & ((Znth ((i * r) + y_id670) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id670 ~= 0)) & (y_id670 ~= (r - 1))) & ((Znth ((i * r) + y_id670) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_50 :: "bool" where
  "solver_safety_wit_50 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 48) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id674::int. (((0 <= y_id674) & (y_id674 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id674 = 0)) | (y_id674 = (r - 1))) & ((Znth ((i * r) + y_id674) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id674 ~= 0)) & (y_id674 ~= (r - 1))) & ((Znth ((i * r) + y_id674) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_51 :: "bool" where
  "solver_safety_wit_51 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int).
      ((i >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int).
      ((2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> (((Znth i bits 0) = 48) | ((Znth i bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 447)\<rceil>\<^sub>p &&
  \<lceil>((0 * 0) <= n)\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      ((((r + 1) * (r + 1)) <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id681::int. (((0 <= k_id681) & (k_id681 < n)) \<longrightarrow> (((Znth k_id681 bits 0) = 48) | ((Znth k_id681 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (r + 1))\<rceil>\<^sub>p &&
  \<lceil>((r + 1) <= 447)\<rceil>\<^sub>p &&
  \<lceil>(((r + 1) * (r + 1)) <= n)\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))"

abbreviation solver_entail_wit_3 :: "bool" where
  "solver_entail_wit_3 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      (((r * r) = n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id683::int. (((0 <= k_id683) & (k_id683 < n)) \<longrightarrow> (((Znth k_id683 bits 0) = 48) | ((Znth k_id683 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < 0)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48))))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int).
      (((r * r) = n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id686::int. (((0 <= k_id686) & (k_id686 < n)) \<longrightarrow> (((Znth k_id686 bits 0) = 48) | ((Znth k_id686 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> x_id687::int. (\<forall> y_id688::int. (((((0 <= x_id687) & (x_id687 < 0)) & (0 <= y_id688)) & (y_id688 < r)) \<longrightarrow> ((((((x_id687 = 0) | (x_id687 = (r - 1))) | (y_id688 = 0)) | (y_id688 = (r - 1))) & ((Znth ((x_id687 * r) + y_id688) bits 0) = 49)) | (((((x_id687 ~= 0) & (x_id687 ~= (r - 1))) & (y_id688 ~= 0)) & (y_id688 ~= (r - 1))) & ((Znth ((x_id687 * r) + y_id688) bits 0) = 48))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_3_split_goal_1 :: "bool" where
  "solver_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int).
      (((r * r) = n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < 0)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48))))))))"

abbreviation solver_entail_wit_4 :: "bool" where
  "solver_entail_wit_4 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int).
      ((i < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id695::int. (((0 <= k_id695) & (k_id695 < n)) \<longrightarrow> (((Znth k_id695 bits 0) = 48) | ((Znth k_id695 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id696::int. (\<forall> y_id697::int. (((((0 <= x_id696) & (x_id696 < i)) & (0 <= y_id697)) & (y_id697 < r)) \<longrightarrow> ((((((x_id696 = 0) | (x_id696 = (r - 1))) | (y_id697 = 0)) | (y_id697 = (r - 1))) & ((Znth ((x_id696 * r) + y_id697) bits 0) = 49)) | (((((x_id696 ~= 0) & (x_id696 ~= (r - 1))) & (y_id697 ~= 0)) & (y_id697 ~= (r - 1))) & ((Znth ((x_id696 * r) + y_id697) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id698::int. (((0 <= y_id698) & (y_id698 < 0)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id698 = 0)) | (y_id698 = (r - 1))) & ((Znth ((i * r) + y_id698) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id698 ~= 0)) & (y_id698 ~= (r - 1))) & ((Znth ((i * r) + y_id698) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int).
      ((i < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id699::int. (((0 <= k_id699) & (k_id699 < n)) \<longrightarrow> (((Znth k_id699 bits 0) = 48) | ((Znth k_id699 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x_id700::int. (\<forall> y_id701::int. (((((0 <= x_id700) & (x_id700 < i)) & (0 <= y_id701)) & (y_id701 < r)) \<longrightarrow> ((((((x_id700 = 0) | (x_id700 = (r - 1))) | (y_id701 = 0)) | (y_id701 = (r - 1))) & ((Znth ((x_id700 * r) + y_id701) bits 0) = 49)) | (((((x_id700 ~= 0) & (x_id700 ~= (r - 1))) & (y_id701 ~= 0)) & (y_id701 ~= (r - 1))) & ((Znth ((x_id700 * r) + y_id701) bits 0) = 48)))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> y_id702::int. (((0 <= y_id702) & (y_id702 < 0)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id702 = 0)) | (y_id702 = (r - 1))) & ((Znth ((i * r) + y_id702) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id702 ~= 0)) & (y_id702 ~= (r - 1))) & ((Znth ((i * r) + y_id702) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_split_goal_1 :: "bool" where
  "solver_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int).
      ((i < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id706::int. (((0 <= y_id706) & (y_id706 < 0)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id706 = 0)) | (y_id706 = (r - 1))) & ((Znth ((i * r) + y_id706) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id706 ~= 0)) & (y_id706 ~= (r - 1))) & ((Znth ((i * r) + y_id706) bits 0) = 48)))))))"

abbreviation solver_entail_wit_5_1 :: "bool" where
  "solver_entail_wit_5_1 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id710::int. (((0 <= y_id710) & (y_id710 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id710 = 0)) | (y_id710 = (r - 1))) & ((Znth ((i * r) + y_id710) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id710 ~= 0)) & (y_id710 ~= (r - 1))) & ((Znth ((i * r) + y_id710) bits 0) = 48))))) \<longrightarrow>
      ((  (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j = 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id711::int. (((0 <= k_id711) & (k_id711 < n)) \<longrightarrow> (((Znth k_id711 bits 0) = 48) | ((Znth k_id711 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id712::int. (\<forall> y_id713::int. (((((0 <= x_id712) & (x_id712 < i)) & (0 <= y_id713)) & (y_id713 < r)) \<longrightarrow> ((((((x_id712 = 0) | (x_id712 = (r - 1))) | (y_id713 = 0)) | (y_id713 = (r - 1))) & ((Znth ((x_id712 * r) + y_id713) bits 0) = 49)) | (((((x_id712 ~= 0) & (x_id712 ~= (r - 1))) & (y_id713 ~= 0)) & (y_id713 ~= (r - 1))) & ((Znth ((x_id712 * r) + y_id713) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id714::int. (((0 <= y_id714) & (y_id714 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id714 = 0)) | (y_id714 = (r - 1))) & ((Znth ((i * r) + y_id714) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id714 ~= 0)) & (y_id714 ~= (r - 1))) & ((Znth ((i * r) + y_id714) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id715::int. (((0 <= k_id715) & (k_id715 < n)) \<longrightarrow> (((Znth k_id715 bits 0) = 48) | ((Znth k_id715 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id716::int. (\<forall> y_id717::int. (((((0 <= x_id716) & (x_id716 < i)) & (0 <= y_id717)) & (y_id717 < r)) \<longrightarrow> ((((((x_id716 = 0) | (x_id716 = (r - 1))) | (y_id717 = 0)) | (y_id717 = (r - 1))) & ((Znth ((x_id716 * r) + y_id717) bits 0) = 49)) | (((((x_id716 ~= 0) & (x_id716 ~= (r - 1))) & (y_id717 ~= 0)) & (y_id717 ~= (r - 1))) & ((Znth ((x_id716 * r) + y_id717) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id718::int. (((0 <= y_id718) & (y_id718 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id718 = 0)) | (y_id718 = (r - 1))) & ((Znth ((i * r) + y_id718) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id718 ~= 0)) & (y_id718 ~= (r - 1))) & ((Znth ((i * r) + y_id718) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((i * r) + 0) < (r * r))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_5_1_split_goal_1 :: "bool" where
  "solver_entail_wit_5_1_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id722::int. (((0 <= y_id722) & (y_id722 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id722 = 0)) | (y_id722 = (r - 1))) & ((Znth ((i * r) + y_id722) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id722 ~= 0)) & (y_id722 ~= (r - 1))) & ((Znth ((i * r) + y_id722) bits 0) = 48))))) \<longrightarrow>
      (((i * r) + 0) < (r * r))))"

abbreviation solver_entail_wit_5_2 :: "bool" where
  "solver_entail_wit_5_2 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id726::int. (((0 <= y_id726) & (y_id726 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id726 = 0)) | (y_id726 = (r - 1))) & ((Znth ((i * r) + y_id726) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id726 ~= 0)) & (y_id726 ~= (r - 1))) & ((Znth ((i * r) + y_id726) bits 0) = 48))))) \<longrightarrow>
      ((  (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i = 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id727::int. (((0 <= k_id727) & (k_id727 < n)) \<longrightarrow> (((Znth k_id727 bits 0) = 48) | ((Znth k_id727 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id728::int. (\<forall> y_id729::int. (((((0 <= x_id728) & (x_id728 < i)) & (0 <= y_id729)) & (y_id729 < r)) \<longrightarrow> ((((((x_id728 = 0) | (x_id728 = (r - 1))) | (y_id729 = 0)) | (y_id729 = (r - 1))) & ((Znth ((x_id728 * r) + y_id729) bits 0) = 49)) | (((((x_id728 ~= 0) & (x_id728 ~= (r - 1))) & (y_id729 ~= 0)) & (y_id729 ~= (r - 1))) & ((Znth ((x_id728 * r) + y_id729) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id730::int. (((0 <= y_id730) & (y_id730 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id730 = 0)) | (y_id730 = (r - 1))) & ((Znth ((i * r) + y_id730) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id730 ~= 0)) & (y_id730 ~= (r - 1))) & ((Znth ((i * r) + y_id730) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s n bits)))))"

abbreviation solver_entail_wit_5_3 :: "bool" where
  "solver_entail_wit_5_3 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id734::int. (((0 <= y_id734) & (y_id734 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id734 = 0)) | (y_id734 = (r - 1))) & ((Znth ((i * r) + y_id734) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id734 ~= 0)) & (y_id734 ~= (r - 1))) & ((Znth ((i * r) + y_id734) bits 0) = 48))))) \<longrightarrow>
      ((  (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i = (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id735::int. (((0 <= k_id735) & (k_id735 < n)) \<longrightarrow> (((Znth k_id735 bits 0) = 48) | ((Znth k_id735 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id736::int. (\<forall> y_id737::int. (((((0 <= x_id736) & (x_id736 < i)) & (0 <= y_id737)) & (y_id737 < r)) \<longrightarrow> ((((((x_id736 = 0) | (x_id736 = (r - 1))) | (y_id737 = 0)) | (y_id737 = (r - 1))) & ((Znth ((x_id736 * r) + y_id737) bits 0) = 49)) | (((((x_id736 ~= 0) & (x_id736 ~= (r - 1))) & (y_id737 ~= 0)) & (y_id737 ~= (r - 1))) & ((Znth ((x_id736 * r) + y_id737) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id738::int. (((0 <= y_id738) & (y_id738 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id738 = 0)) | (y_id738 = (r - 1))) & ((Znth ((i * r) + y_id738) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id738 ~= 0)) & (y_id738 ~= (r - 1))) & ((Znth ((i * r) + y_id738) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id739::int. (((0 <= k_id739) & (k_id739 < n)) \<longrightarrow> (((Znth k_id739 bits 0) = 48) | ((Znth k_id739 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id740::int. (\<forall> y_id741::int. (((((0 <= x_id740) & (x_id740 < i)) & (0 <= y_id741)) & (y_id741 < r)) \<longrightarrow> ((((((x_id740 = 0) | (x_id740 = (r - 1))) | (y_id741 = 0)) | (y_id741 = (r - 1))) & ((Znth ((x_id740 * r) + y_id741) bits 0) = 49)) | (((((x_id740 ~= 0) & (x_id740 ~= (r - 1))) & (y_id741 ~= 0)) & (y_id741 ~= (r - 1))) & ((Znth ((x_id740 * r) + y_id741) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id742::int. (((0 <= y_id742) & (y_id742 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id742 = 0)) | (y_id742 = (r - 1))) & ((Znth ((i * r) + y_id742) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id742 ~= 0)) & (y_id742 ~= (r - 1))) & ((Znth ((i * r) + y_id742) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((((r - 1) * r) + j) < (r * r))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_5_3_split_goal_1 :: "bool" where
  "solver_entail_wit_5_3_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id746::int. (((0 <= y_id746) & (y_id746 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id746 = 0)) | (y_id746 = (r - 1))) & ((Znth ((i * r) + y_id746) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id746 ~= 0)) & (y_id746 ~= (r - 1))) & ((Znth ((i * r) + y_id746) bits 0) = 48))))) \<longrightarrow>
      ((((r - 1) * r) + j) < (r * r))))"

abbreviation solver_entail_wit_5_4 :: "bool" where
  "solver_entail_wit_5_4 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id750::int. (((0 <= y_id750) & (y_id750 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id750 = 0)) | (y_id750 = (r - 1))) & ((Znth ((i * r) + y_id750) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id750 ~= 0)) & (y_id750 ~= (r - 1))) & ((Znth ((i * r) + y_id750) bits 0) = 48))))) \<longrightarrow>
      ((  (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j = (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id751::int. (((0 <= k_id751) & (k_id751 < n)) \<longrightarrow> (((Znth k_id751 bits 0) = 48) | ((Znth k_id751 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id752::int. (\<forall> y_id753::int. (((((0 <= x_id752) & (x_id752 < i)) & (0 <= y_id753)) & (y_id753 < r)) \<longrightarrow> ((((((x_id752 = 0) | (x_id752 = (r - 1))) | (y_id753 = 0)) | (y_id753 = (r - 1))) & ((Znth ((x_id752 * r) + y_id753) bits 0) = 49)) | (((((x_id752 ~= 0) & (x_id752 ~= (r - 1))) & (y_id753 ~= 0)) & (y_id753 ~= (r - 1))) & ((Znth ((x_id752 * r) + y_id753) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id754::int. (((0 <= y_id754) & (y_id754 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id754 = 0)) | (y_id754 = (r - 1))) & ((Znth ((i * r) + y_id754) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id754 ~= 0)) & (y_id754 ~= (r - 1))) & ((Znth ((i * r) + y_id754) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 49)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 1)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id755::int. (((0 <= k_id755) & (k_id755 < n)) \<longrightarrow> (((Znth k_id755 bits 0) = 48) | ((Znth k_id755 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id756::int. (\<forall> y_id757::int. (((((0 <= x_id756) & (x_id756 < i)) & (0 <= y_id757)) & (y_id757 < r)) \<longrightarrow> ((((((x_id756 = 0) | (x_id756 = (r - 1))) | (y_id757 = 0)) | (y_id757 = (r - 1))) & ((Znth ((x_id756 * r) + y_id757) bits 0) = 49)) | (((((x_id756 ~= 0) & (x_id756 ~= (r - 1))) & (y_id757 ~= 0)) & (y_id757 ~= (r - 1))) & ((Znth ((x_id756 * r) + y_id757) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id758::int. (((0 <= y_id758) & (y_id758 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id758 = 0)) | (y_id758 = (r - 1))) & ((Znth ((i * r) + y_id758) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id758 ~= 0)) & (y_id758 ~= (r - 1))) & ((Znth ((i * r) + y_id758) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((i * r) + (r - 1)) < (r * r))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_5_4_split_goal_1 :: "bool" where
  "solver_entail_wit_5_4_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id762::int. (((0 <= y_id762) & (y_id762 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id762 = 0)) | (y_id762 = (r - 1))) & ((Znth ((i * r) + y_id762) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id762 ~= 0)) & (y_id762 ~= (r - 1))) & ((Znth ((i * r) + y_id762) bits 0) = 48))))) \<longrightarrow>
      (((i * r) + (r - 1)) < (r * r))))"

abbreviation solver_entail_wit_5_5 :: "bool" where
  "solver_entail_wit_5_5 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id766::int. (((0 <= y_id766) & (y_id766 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id766 = 0)) | (y_id766 = (r - 1))) & ((Znth ((i * r) + y_id766) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id766 ~= 0)) & (y_id766 ~= (r - 1))) & ((Znth ((i * r) + y_id766) bits 0) = 48))))) \<longrightarrow>
      ((  (store_char (cenv_variable_address qcp_selected_env ''want'') 48)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id767::int. (((0 <= k_id767) & (k_id767 < n)) \<longrightarrow> (((Znth k_id767 bits 0) = 48) | ((Znth k_id767 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id768::int. (\<forall> y_id769::int. (((((0 <= x_id768) & (x_id768 < i)) & (0 <= y_id769)) & (y_id769 < r)) \<longrightarrow> ((((((x_id768 = 0) | (x_id768 = (r - 1))) | (y_id769 = 0)) | (y_id769 = (r - 1))) & ((Znth ((x_id768 * r) + y_id769) bits 0) = 49)) | (((((x_id768 ~= 0) & (x_id768 ~= (r - 1))) & (y_id769 ~= 0)) & (y_id769 ~= (r - 1))) & ((Znth ((x_id768 * r) + y_id769) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id770::int. (((0 <= y_id770) & (y_id770 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id770 = 0)) | (y_id770 = (r - 1))) & ((Znth ((i * r) + y_id770) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id770 ~= 0)) & (y_id770 ~= (r - 1))) & ((Znth ((i * r) + y_id770) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''r'') # INT |-> r)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''want'') 48)
  ** ((cenv_variable_address qcp_selected_env ''border'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id771::int. (((0 <= k_id771) & (k_id771 < n)) \<longrightarrow> (((Znth k_id771 bits 0) = 48) | ((Znth k_id771 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id772::int. (\<forall> y_id773::int. (((((0 <= x_id772) & (x_id772 < i)) & (0 <= y_id773)) & (y_id773 < r)) \<longrightarrow> ((((((x_id772 = 0) | (x_id772 = (r - 1))) | (y_id773 = 0)) | (y_id773 = (r - 1))) & ((Znth ((x_id772 * r) + y_id773) bits 0) = 49)) | (((((x_id772 ~= 0) & (x_id772 ~= (r - 1))) & (y_id773 ~= 0)) & (y_id773 ~= (r - 1))) & ((Znth ((x_id772 * r) + y_id773) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id774::int. (((0 <= y_id774) & (y_id774 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id774 = 0)) | (y_id774 = (r - 1))) & ((Znth ((i * r) + y_id774) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id774 ~= 0)) & (y_id774 ~= (r - 1))) & ((Znth ((i * r) + y_id774) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((i * r) + j) < (r * r))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_5_5_split_goal_1 :: "bool" where
  "solver_entail_wit_5_5_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j <= INT_MAX) \<longrightarrow>
      (i <= INT_MAX) \<longrightarrow>
      (r <= INT_MAX) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (j >= INT_MIN) \<longrightarrow>
      (i >= INT_MIN) \<longrightarrow>
      (r >= INT_MIN) \<longrightarrow>
      (n >= INT_MIN) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id778::int. (((0 <= y_id778) & (y_id778 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id778 = 0)) | (y_id778 = (r - 1))) & ((Znth ((i * r) + y_id778) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id778 ~= 0)) & (y_id778 ~= (r - 1))) & ((Znth ((i * r) + y_id778) bits 0) = 48))))) \<longrightarrow>
      (((i * r) + j) < (r * r))))"

abbreviation solver_entail_wit_6 :: "bool" where
  "solver_entail_wit_6 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((j >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id782::int. (((0 <= y_id782) & (y_id782 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id782 = 0)) | (y_id782 = (r - 1))) & ((Znth ((i * r) + y_id782) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id782 ~= 0)) & (y_id782 ~= (r - 1))) & ((Znth ((i * r) + y_id782) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id783::int. (((0 <= k_id783) & (k_id783 < n)) \<longrightarrow> (((Znth k_id783 bits 0) = 48) | ((Znth k_id783 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id784::int. (\<forall> y_id785::int. (((((0 <= x_id784) & (x_id784 < (i + 1))) & (0 <= y_id785)) & (y_id785 < r)) \<longrightarrow> ((((((x_id784 = 0) | (x_id784 = (r - 1))) | (y_id785 = 0)) | (y_id785 = (r - 1))) & ((Znth ((x_id784 * r) + y_id785) bits 0) = 49)) | (((((x_id784 ~= 0) & (x_id784 ~= (r - 1))) & (y_id785 ~= 0)) & (y_id785 ~= (r - 1))) & ((Znth ((x_id784 * r) + y_id785) bits 0) = 48))))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id786::int. (((0 <= k_id786) & (k_id786 < n)) \<longrightarrow> (((Znth k_id786 bits 0) = 48) | ((Znth k_id786 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id787::int. (\<forall> y_id788::int. (((((0 <= x_id787) & (x_id787 < i)) & (0 <= y_id788)) & (y_id788 < r)) \<longrightarrow> ((((((x_id787 = 0) | (x_id787 = (r - 1))) | (y_id788 = 0)) | (y_id788 = (r - 1))) & ((Znth ((x_id787 * r) + y_id788) bits 0) = 49)) | (((((x_id787 ~= 0) & (x_id787 ~= (r - 1))) & (y_id788 ~= 0)) & (y_id788 ~= (r - 1))) & ((Znth ((x_id787 * r) + y_id788) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id789::int. (((0 <= y_id789) & (y_id789 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id789 = 0)) | (y_id789 = (r - 1))) & ((Znth ((i * r) + y_id789) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id789 ~= 0)) & (y_id789 ~= (r - 1))) & ((Znth ((i * r) + y_id789) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> x_id790::int. (\<forall> y_id791::int. (((((0 <= x_id790) & (x_id790 < (i + 1))) & (0 <= y_id791)) & (y_id791 < r)) \<longrightarrow> ((((((x_id790 = 0) | (x_id790 = (r - 1))) | (y_id791 = 0)) | (y_id791 = (r - 1))) & ((Znth ((x_id790 * r) + y_id791) bits 0) = 49)) | (((((x_id790 ~= 0) & (x_id790 ~= (r - 1))) & (y_id791 ~= 0)) & (y_id791 ~= (r - 1))) & ((Znth ((x_id790 * r) + y_id791) bits 0) = 48))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_6_split_goal_1 :: "bool" where
  "solver_entail_wit_6_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      ((j >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id795::int. (((0 <= y_id795) & (y_id795 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id795 = 0)) | (y_id795 = (r - 1))) & ((Znth ((i * r) + y_id795) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id795 ~= 0)) & (y_id795 ~= (r - 1))) & ((Znth ((i * r) + y_id795) bits 0) = 48))))) \<longrightarrow>
      (\<forall> x_id796::int. (\<forall> y_id797::int. (((((0 <= x_id796) & (x_id796 < (i + 1))) & (0 <= y_id797)) & (y_id797 < r)) \<longrightarrow> ((((((x_id796 = 0) | (x_id796 = (r - 1))) | (y_id797 = 0)) | (y_id797 = (r - 1))) & ((Znth ((x_id796 * r) + y_id797) bits 0) = 49)) | (((((x_id796 ~= 0) & (x_id796 ~= (r - 1))) & (y_id797 ~= 0)) & (y_id797 ~= (r - 1))) & ((Znth ((x_id796 * r) + y_id797) bits 0) = 48))))))))"

abbreviation solver_entail_wit_7_1 :: "bool" where
  "solver_entail_wit_7_1 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id801::int. (((0 <= y_id801) & (y_id801 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id801 = 0)) | (y_id801 = (r - 1))) & ((Znth ((i * r) + y_id801) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id801 ~= 0)) & (y_id801 ~= (r - 1))) & ((Znth ((i * r) + y_id801) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id802::int. (((0 <= k_id802) & (k_id802 < n)) \<longrightarrow> (((Znth k_id802 bits 0) = 48) | ((Znth k_id802 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id803::int. (\<forall> y_id804::int. (((((0 <= x_id803) & (x_id803 < i)) & (0 <= y_id804)) & (y_id804 < r)) \<longrightarrow> ((((((x_id803 = 0) | (x_id803 = (r - 1))) | (y_id804 = 0)) | (y_id804 = (r - 1))) & ((Znth ((x_id803 * r) + y_id804) bits 0) = 49)) | (((((x_id803 ~= 0) & (x_id803 ~= (r - 1))) & (y_id804 ~= 0)) & (y_id804 ~= (r - 1))) & ((Znth ((x_id803 * r) + y_id804) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id805::int. (((0 <= y_id805) & (y_id805 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id805 = 0)) | (y_id805 = (r - 1))) & ((Znth ((i * r) + y_id805) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id805 ~= 0)) & (y_id805 ~= (r - 1))) & ((Znth ((i * r) + y_id805) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id806::int. (((0 <= k_id806) & (k_id806 < n)) \<longrightarrow> (((Znth k_id806 bits 0) = 48) | ((Znth k_id806 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id807::int. (\<forall> y_id808::int. (((((0 <= x_id807) & (x_id807 < i)) & (0 <= y_id808)) & (y_id808 < r)) \<longrightarrow> ((((((x_id807 = 0) | (x_id807 = (r - 1))) | (y_id808 = 0)) | (y_id808 = (r - 1))) & ((Znth ((x_id807 * r) + y_id808) bits 0) = 49)) | (((((x_id807 ~= 0) & (x_id807 ~= (r - 1))) & (y_id808 ~= 0)) & (y_id808 ~= (r - 1))) & ((Znth ((x_id807 * r) + y_id808) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id809::int. (((0 <= y_id809) & (y_id809 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id809 = 0)) | (y_id809 = (r - 1))) & ((Znth ((i * r) + y_id809) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id809 ~= 0)) & (y_id809 ~= (r - 1))) & ((Znth ((i * r) + y_id809) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> y_id810::int. (((0 <= y_id810) & (y_id810 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id810 = 0)) | (y_id810 = (r - 1))) & ((Znth ((i * r) + y_id810) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id810 ~= 0)) & (y_id810 ~= (r - 1))) & ((Znth ((i * r) + y_id810) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_7_1_split_goal_1 :: "bool" where
  "solver_entail_wit_7_1_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id814::int. (((0 <= y_id814) & (y_id814 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id814 = 0)) | (y_id814 = (r - 1))) & ((Znth ((i * r) + y_id814) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id814 ~= 0)) & (y_id814 ~= (r - 1))) & ((Znth ((i * r) + y_id814) bits 0) = 48))))) \<longrightarrow>
      (\<forall> y_id815::int. (((0 <= y_id815) & (y_id815 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id815 = 0)) | (y_id815 = (r - 1))) & ((Znth ((i * r) + y_id815) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id815 ~= 0)) & (y_id815 ~= (r - 1))) & ((Znth ((i * r) + y_id815) bits 0) = 48)))))))"

abbreviation solver_entail_wit_7_2 :: "bool" where
  "solver_entail_wit_7_2 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id819::int. (((0 <= y_id819) & (y_id819 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id819 = 0)) | (y_id819 = (r - 1))) & ((Znth ((i * r) + y_id819) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id819 ~= 0)) & (y_id819 ~= (r - 1))) & ((Znth ((i * r) + y_id819) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id820::int. (((0 <= k_id820) & (k_id820 < n)) \<longrightarrow> (((Znth k_id820 bits 0) = 48) | ((Znth k_id820 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id821::int. (\<forall> y_id822::int. (((((0 <= x_id821) & (x_id821 < i)) & (0 <= y_id822)) & (y_id822 < r)) \<longrightarrow> ((((((x_id821 = 0) | (x_id821 = (r - 1))) | (y_id822 = 0)) | (y_id822 = (r - 1))) & ((Znth ((x_id821 * r) + y_id822) bits 0) = 49)) | (((((x_id821 ~= 0) & (x_id821 ~= (r - 1))) & (y_id822 ~= 0)) & (y_id822 ~= (r - 1))) & ((Znth ((x_id821 * r) + y_id822) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id823::int. (((0 <= y_id823) & (y_id823 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id823 = 0)) | (y_id823 = (r - 1))) & ((Znth ((i * r) + y_id823) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id823 ~= 0)) & (y_id823 ~= (r - 1))) & ((Znth ((i * r) + y_id823) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id824::int. (((0 <= k_id824) & (k_id824 < n)) \<longrightarrow> (((Znth k_id824 bits 0) = 48) | ((Znth k_id824 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id825::int. (\<forall> y_id826::int. (((((0 <= x_id825) & (x_id825 < i)) & (0 <= y_id826)) & (y_id826 < r)) \<longrightarrow> ((((((x_id825 = 0) | (x_id825 = (r - 1))) | (y_id826 = 0)) | (y_id826 = (r - 1))) & ((Znth ((x_id825 * r) + y_id826) bits 0) = 49)) | (((((x_id825 ~= 0) & (x_id825 ~= (r - 1))) & (y_id826 ~= 0)) & (y_id826 ~= (r - 1))) & ((Znth ((x_id825 * r) + y_id826) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id827::int. (((0 <= y_id827) & (y_id827 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id827 = 0)) | (y_id827 = (r - 1))) & ((Znth ((i * r) + y_id827) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id827 ~= 0)) & (y_id827 ~= (r - 1))) & ((Znth ((i * r) + y_id827) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> y_id828::int. (((0 <= y_id828) & (y_id828 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id828 = 0)) | (y_id828 = (r - 1))) & ((Znth ((i * r) + y_id828) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id828 ~= 0)) & (y_id828 ~= (r - 1))) & ((Znth ((i * r) + y_id828) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_7_2_split_goal_1 :: "bool" where
  "solver_entail_wit_7_2_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id832::int. (((0 <= y_id832) & (y_id832 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id832 = 0)) | (y_id832 = (r - 1))) & ((Znth ((i * r) + y_id832) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id832 ~= 0)) & (y_id832 ~= (r - 1))) & ((Znth ((i * r) + y_id832) bits 0) = 48))))) \<longrightarrow>
      (\<forall> y_id833::int. (((0 <= y_id833) & (y_id833 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id833 = 0)) | (y_id833 = (r - 1))) & ((Znth ((i * r) + y_id833) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id833 ~= 0)) & (y_id833 ~= (r - 1))) & ((Znth ((i * r) + y_id833) bits 0) = 48)))))))"

abbreviation solver_entail_wit_7_3 :: "bool" where
  "solver_entail_wit_7_3 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id837::int. (((0 <= y_id837) & (y_id837 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id837 = 0)) | (y_id837 = (r - 1))) & ((Znth ((i * r) + y_id837) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id837 ~= 0)) & (y_id837 ~= (r - 1))) & ((Znth ((i * r) + y_id837) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id838::int. (((0 <= k_id838) & (k_id838 < n)) \<longrightarrow> (((Znth k_id838 bits 0) = 48) | ((Znth k_id838 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id839::int. (\<forall> y_id840::int. (((((0 <= x_id839) & (x_id839 < i)) & (0 <= y_id840)) & (y_id840 < r)) \<longrightarrow> ((((((x_id839 = 0) | (x_id839 = (r - 1))) | (y_id840 = 0)) | (y_id840 = (r - 1))) & ((Znth ((x_id839 * r) + y_id840) bits 0) = 49)) | (((((x_id839 ~= 0) & (x_id839 ~= (r - 1))) & (y_id840 ~= 0)) & (y_id840 ~= (r - 1))) & ((Znth ((x_id839 * r) + y_id840) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id841::int. (((0 <= y_id841) & (y_id841 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id841 = 0)) | (y_id841 = (r - 1))) & ((Znth ((i * r) + y_id841) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id841 ~= 0)) & (y_id841 ~= (r - 1))) & ((Znth ((i * r) + y_id841) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id842::int. (((0 <= k_id842) & (k_id842 < n)) \<longrightarrow> (((Znth k_id842 bits 0) = 48) | ((Znth k_id842 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id843::int. (\<forall> y_id844::int. (((((0 <= x_id843) & (x_id843 < i)) & (0 <= y_id844)) & (y_id844 < r)) \<longrightarrow> ((((((x_id843 = 0) | (x_id843 = (r - 1))) | (y_id844 = 0)) | (y_id844 = (r - 1))) & ((Znth ((x_id843 * r) + y_id844) bits 0) = 49)) | (((((x_id843 ~= 0) & (x_id843 ~= (r - 1))) & (y_id844 ~= 0)) & (y_id844 ~= (r - 1))) & ((Znth ((x_id843 * r) + y_id844) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id845::int. (((0 <= y_id845) & (y_id845 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id845 = 0)) | (y_id845 = (r - 1))) & ((Znth ((i * r) + y_id845) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id845 ~= 0)) & (y_id845 ~= (r - 1))) & ((Znth ((i * r) + y_id845) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> y_id846::int. (((0 <= y_id846) & (y_id846 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id846 = 0)) | (y_id846 = (r - 1))) & ((Znth ((i * r) + y_id846) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id846 ~= 0)) & (y_id846 ~= (r - 1))) & ((Znth ((i * r) + y_id846) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_7_3_split_goal_1 :: "bool" where
  "solver_entail_wit_7_3_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id850::int. (((0 <= y_id850) & (y_id850 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id850 = 0)) | (y_id850 = (r - 1))) & ((Znth ((i * r) + y_id850) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id850 ~= 0)) & (y_id850 ~= (r - 1))) & ((Znth ((i * r) + y_id850) bits 0) = 48))))) \<longrightarrow>
      (\<forall> y_id851::int. (((0 <= y_id851) & (y_id851 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id851 = 0)) | (y_id851 = (r - 1))) & ((Znth ((i * r) + y_id851) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id851 ~= 0)) & (y_id851 ~= (r - 1))) & ((Znth ((i * r) + y_id851) bits 0) = 48)))))))"

abbreviation solver_entail_wit_7_4 :: "bool" where
  "solver_entail_wit_7_4 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id855::int. (((0 <= y_id855) & (y_id855 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id855 = 0)) | (y_id855 = (r - 1))) & ((Znth ((i * r) + y_id855) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id855 ~= 0)) & (y_id855 ~= (r - 1))) & ((Znth ((i * r) + y_id855) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id856::int. (((0 <= k_id856) & (k_id856 < n)) \<longrightarrow> (((Znth k_id856 bits 0) = 48) | ((Znth k_id856 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id857::int. (\<forall> y_id858::int. (((((0 <= x_id857) & (x_id857 < i)) & (0 <= y_id858)) & (y_id858 < r)) \<longrightarrow> ((((((x_id857 = 0) | (x_id857 = (r - 1))) | (y_id858 = 0)) | (y_id858 = (r - 1))) & ((Znth ((x_id857 * r) + y_id858) bits 0) = 49)) | (((((x_id857 ~= 0) & (x_id857 ~= (r - 1))) & (y_id858 ~= 0)) & (y_id858 ~= (r - 1))) & ((Znth ((x_id857 * r) + y_id858) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id859::int. (((0 <= y_id859) & (y_id859 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id859 = 0)) | (y_id859 = (r - 1))) & ((Znth ((i * r) + y_id859) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id859 ~= 0)) & (y_id859 ~= (r - 1))) & ((Znth ((i * r) + y_id859) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id860::int. (((0 <= k_id860) & (k_id860 < n)) \<longrightarrow> (((Znth k_id860 bits 0) = 48) | ((Znth k_id860 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id861::int. (\<forall> y_id862::int. (((((0 <= x_id861) & (x_id861 < i)) & (0 <= y_id862)) & (y_id862 < r)) \<longrightarrow> ((((((x_id861 = 0) | (x_id861 = (r - 1))) | (y_id862 = 0)) | (y_id862 = (r - 1))) & ((Znth ((x_id861 * r) + y_id862) bits 0) = 49)) | (((((x_id861 ~= 0) & (x_id861 ~= (r - 1))) & (y_id862 ~= 0)) & (y_id862 ~= (r - 1))) & ((Znth ((x_id861 * r) + y_id862) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id863::int. (((0 <= y_id863) & (y_id863 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id863 = 0)) | (y_id863 = (r - 1))) & ((Znth ((i * r) + y_id863) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id863 ~= 0)) & (y_id863 ~= (r - 1))) & ((Znth ((i * r) + y_id863) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> y_id864::int. (((0 <= y_id864) & (y_id864 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id864 = 0)) | (y_id864 = (r - 1))) & ((Znth ((i * r) + y_id864) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id864 ~= 0)) & (y_id864 ~= (r - 1))) & ((Znth ((i * r) + y_id864) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_7_4_split_goal_1 :: "bool" where
  "solver_entail_wit_7_4_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id868::int. (((0 <= y_id868) & (y_id868 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id868 = 0)) | (y_id868 = (r - 1))) & ((Znth ((i * r) + y_id868) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id868 ~= 0)) & (y_id868 ~= (r - 1))) & ((Znth ((i * r) + y_id868) bits 0) = 48))))) \<longrightarrow>
      (\<forall> y_id869::int. (((0 <= y_id869) & (y_id869 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id869 = 0)) | (y_id869 = (r - 1))) & ((Znth ((i * r) + y_id869) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id869 ~= 0)) & (y_id869 ~= (r - 1))) & ((Znth ((i * r) + y_id869) bits 0) = 48)))))))"

abbreviation solver_entail_wit_7_5 :: "bool" where
  "solver_entail_wit_7_5 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) = 48) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id873::int. (((0 <= y_id873) & (y_id873 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id873 = 0)) | (y_id873 = (r - 1))) & ((Znth ((i * r) + y_id873) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id873 ~= 0)) & (y_id873 ~= (r - 1))) & ((Znth ((i * r) + y_id873) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id874::int. (((0 <= k_id874) & (k_id874 < n)) \<longrightarrow> (((Znth k_id874 bits 0) = 48) | ((Znth k_id874 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id875::int. (\<forall> y_id876::int. (((((0 <= x_id875) & (x_id875 < i)) & (0 <= y_id876)) & (y_id876 < r)) \<longrightarrow> ((((((x_id875 = 0) | (x_id875 = (r - 1))) | (y_id876 = 0)) | (y_id876 = (r - 1))) & ((Znth ((x_id875 * r) + y_id876) bits 0) = 49)) | (((((x_id875 ~= 0) & (x_id875 ~= (r - 1))) & (y_id876 ~= 0)) & (y_id876 ~= (r - 1))) & ((Znth ((x_id875 * r) + y_id876) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id877::int. (((0 <= y_id877) & (y_id877 < (j + 1))) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id877 = 0)) | (y_id877 = (r - 1))) & ((Znth ((i * r) + y_id877) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id877 ~= 0)) & (y_id877 ~= (r - 1))) & ((Znth ((i * r) + y_id877) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int).
      ((i >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(Spec bits (1::int))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int).
      ((i >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id881::int. (((0 <= k_id881) & (k_id881 < n)) \<longrightarrow> (((Znth k_id881 bits 0) = 48) | ((Znth k_id881 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x_id882::int. (\<forall> y_id883::int. (((((0 <= x_id882) & (x_id882 < i)) & (0 <= y_id883)) & (y_id883 < r)) \<longrightarrow> ((((((x_id882 = 0) | (x_id882 = (r - 1))) | (y_id883 = 0)) | (y_id883 = (r - 1))) & ((Znth ((x_id882 * r) + y_id883) bits 0) = 49)) | (((((x_id882 ~= 0) & (x_id882 ~= (r - 1))) & (y_id883 ~= 0)) & (y_id883 ~= (r - 1))) & ((Znth ((x_id882 * r) + y_id883) bits 0) = 48)))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bits (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int).
      ((i >= r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (Spec bits (1::int))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id890::int. (((0 <= y_id890) & (y_id890 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id890 = 0)) | (y_id890 = (r - 1))) & ((Znth ((i * r) + y_id890) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id890 ~= 0)) & (y_id890 ~= (r - 1))) & ((Znth ((i * r) + y_id890) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id891::int. (((0 <= k_id891) & (k_id891 < n)) \<longrightarrow> (((Znth k_id891 bits 0) = 48) | ((Znth k_id891 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id892::int. (\<forall> y_id893::int. (((((0 <= x_id892) & (x_id892 < i)) & (0 <= y_id893)) & (y_id893 < r)) \<longrightarrow> ((((((x_id892 = 0) | (x_id892 = (r - 1))) | (y_id893 = 0)) | (y_id893 = (r - 1))) & ((Znth ((x_id892 * r) + y_id893) bits 0) = 49)) | (((((x_id892 ~= 0) & (x_id892 ~= (r - 1))) & (y_id893 ~= 0)) & (y_id893 ~= (r - 1))) & ((Znth ((x_id892 * r) + y_id893) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id894::int. (((0 <= y_id894) & (y_id894 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id894 = 0)) | (y_id894 = (r - 1))) & ((Znth ((i * r) + y_id894) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id894 ~= 0)) & (y_id894 ~= (r - 1))) & ((Znth ((i * r) + y_id894) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id898::int. (((0 <= y_id898) & (y_id898 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id898 = 0)) | (y_id898 = (r - 1))) & ((Znth ((i * r) + y_id898) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id898 ~= 0)) & (y_id898 ~= (r - 1))) & ((Znth ((i * r) + y_id898) bits 0) = 48))))) \<longrightarrow>
      (Spec bits (0::int))))"

abbreviation solver_return_wit_3 :: "bool" where
  "solver_return_wit_3 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id902::int. (((0 <= y_id902) & (y_id902 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id902 = 0)) | (y_id902 = (r - 1))) & ((Znth ((i * r) + y_id902) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id902 ~= 0)) & (y_id902 ~= (r - 1))) & ((Znth ((i * r) + y_id902) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id903::int. (((0 <= k_id903) & (k_id903 < n)) \<longrightarrow> (((Znth k_id903 bits 0) = 48) | ((Znth k_id903 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id904::int. (\<forall> y_id905::int. (((((0 <= x_id904) & (x_id904 < i)) & (0 <= y_id905)) & (y_id905 < r)) \<longrightarrow> ((((((x_id904 = 0) | (x_id904 = (r - 1))) | (y_id905 = 0)) | (y_id905 = (r - 1))) & ((Znth ((x_id904 * r) + y_id905) bits 0) = 49)) | (((((x_id904 ~= 0) & (x_id904 ~= (r - 1))) & (y_id905 ~= 0)) & (y_id905 ~= (r - 1))) & ((Znth ((x_id904 * r) + y_id905) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id906::int. (((0 <= y_id906) & (y_id906 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id906 = 0)) | (y_id906 = (r - 1))) & ((Znth ((i * r) + y_id906) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id906 ~= 0)) & (y_id906 ~= (r - 1))) & ((Znth ((i * r) + y_id906) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_3_split_goal_1 :: "bool" where
  "solver_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id910::int. (((0 <= y_id910) & (y_id910 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id910 = 0)) | (y_id910 = (r - 1))) & ((Znth ((i * r) + y_id910) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id910 ~= 0)) & (y_id910 ~= (r - 1))) & ((Znth ((i * r) + y_id910) bits 0) = 48))))) \<longrightarrow>
      (Spec bits (0::int))))"

abbreviation solver_return_wit_4 :: "bool" where
  "solver_return_wit_4 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id914::int. (((0 <= y_id914) & (y_id914 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id914 = 0)) | (y_id914 = (r - 1))) & ((Znth ((i * r) + y_id914) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id914 ~= 0)) & (y_id914 ~= (r - 1))) & ((Znth ((i * r) + y_id914) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id915::int. (((0 <= k_id915) & (k_id915 < n)) \<longrightarrow> (((Znth k_id915 bits 0) = 48) | ((Znth k_id915 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id916::int. (\<forall> y_id917::int. (((((0 <= x_id916) & (x_id916 < i)) & (0 <= y_id917)) & (y_id917 < r)) \<longrightarrow> ((((((x_id916 = 0) | (x_id916 = (r - 1))) | (y_id917 = 0)) | (y_id917 = (r - 1))) & ((Znth ((x_id916 * r) + y_id917) bits 0) = 49)) | (((((x_id916 ~= 0) & (x_id916 ~= (r - 1))) & (y_id917 ~= 0)) & (y_id917 ~= (r - 1))) & ((Znth ((x_id916 * r) + y_id917) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id918::int. (((0 <= y_id918) & (y_id918 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id918 = 0)) | (y_id918 = (r - 1))) & ((Znth ((i * r) + y_id918) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id918 ~= 0)) & (y_id918 ~= (r - 1))) & ((Znth ((i * r) + y_id918) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_4_split_goal_1 :: "bool" where
  "solver_return_wit_4_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id922::int. (((0 <= y_id922) & (y_id922 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id922 = 0)) | (y_id922 = (r - 1))) & ((Znth ((i * r) + y_id922) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id922 ~= 0)) & (y_id922 ~= (r - 1))) & ((Znth ((i * r) + y_id922) bits 0) = 48))))) \<longrightarrow>
      (Spec bits (0::int))))"

abbreviation solver_return_wit_5 :: "bool" where
  "solver_return_wit_5 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id926::int. (((0 <= y_id926) & (y_id926 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id926 = 0)) | (y_id926 = (r - 1))) & ((Znth ((i * r) + y_id926) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id926 ~= 0)) & (y_id926 ~= (r - 1))) & ((Znth ((i * r) + y_id926) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id927::int. (((0 <= k_id927) & (k_id927 < n)) \<longrightarrow> (((Znth k_id927 bits 0) = 48) | ((Znth k_id927 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id928::int. (\<forall> y_id929::int. (((((0 <= x_id928) & (x_id928 < i)) & (0 <= y_id929)) & (y_id929 < r)) \<longrightarrow> ((((((x_id928 = 0) | (x_id928 = (r - 1))) | (y_id929 = 0)) | (y_id929 = (r - 1))) & ((Znth ((x_id928 * r) + y_id929) bits 0) = 49)) | (((((x_id928 ~= 0) & (x_id928 ~= (r - 1))) & (y_id929 ~= 0)) & (y_id929 ~= (r - 1))) & ((Znth ((x_id928 * r) + y_id929) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id930::int. (((0 <= y_id930) & (y_id930 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id930 = 0)) | (y_id930 = (r - 1))) & ((Znth ((i * r) + y_id930) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id930 ~= 0)) & (y_id930 ~= (r - 1))) & ((Znth ((i * r) + y_id930) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_5_split_goal_1 :: "bool" where
  "solver_return_wit_5_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 49) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id934::int. (((0 <= y_id934) & (y_id934 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id934 = 0)) | (y_id934 = (r - 1))) & ((Znth ((i * r) + y_id934) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id934 ~= 0)) & (y_id934 ~= (r - 1))) & ((Znth ((i * r) + y_id934) bits 0) = 48))))) \<longrightarrow>
      (Spec bits (0::int))))"

abbreviation solver_return_wit_6 :: "bool" where
  "solver_return_wit_6 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 48) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id938::int. (((0 <= y_id938) & (y_id938 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id938 = 0)) | (y_id938 = (r - 1))) & ((Znth ((i * r) + y_id938) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id938 ~= 0)) & (y_id938 ~= (r - 1))) & ((Znth ((i * r) + y_id938) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 48) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id939::int. (((0 <= k_id939) & (k_id939 < n)) \<longrightarrow> (((Znth k_id939 bits 0) = 48) | ((Znth k_id939 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x_id940::int. (\<forall> y_id941::int. (((((0 <= x_id940) & (x_id940 < i)) & (0 <= y_id941)) & (y_id941 < r)) \<longrightarrow> ((((((x_id940 = 0) | (x_id940 = (r - 1))) | (y_id941 = 0)) | (y_id941 = (r - 1))) & ((Znth ((x_id940 * r) + y_id941) bits 0) = 49)) | (((((x_id940 ~= 0) & (x_id940 ~= (r - 1))) & (y_id941 ~= 0)) & (y_id941 ~= (r - 1))) & ((Znth ((x_id940 * r) + y_id941) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id942::int. (((0 <= y_id942) & (y_id942 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id942 = 0)) | (y_id942 = (r - 1))) & ((Znth ((i * r) + y_id942) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id942 ~= 0)) & (y_id942 ~= (r - 1))) & ((Znth ((i * r) + y_id942) bits 0) = 48))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_6_split_goal_1 :: "bool" where
  "solver_return_wit_6_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int) (i::int) (j::int).
      (((Znth ((i * r) + j) bits 0) ~= 48) \<longrightarrow>
      (0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id946::int. (((0 <= y_id946) & (y_id946 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id946 = 0)) | (y_id946 = (r - 1))) & ((Znth ((i * r) + y_id946) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id946 ~= 0)) & (y_id946 ~= (r - 1))) & ((Znth ((i * r) + y_id946) bits 0) = 48))))) \<longrightarrow>
      (Spec bits (0::int))))"

abbreviation solver_return_wit_7 :: "bool" where
  "solver_return_wit_7 \<equiv>
    (
(\<forall> (bits::(int list)) (s::int) (n::int) (r::int).
      (((r * r) ~= n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s n bits)))))) \<or>
(
(\<forall> (bits::(int list)) (n::int) (r::int).
      (((r * r) ~= n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k_id948::int. (((0 <= k_id948) & (k_id948 < n)) \<longrightarrow> (((Znth k_id948 bits 0) = 48) | ((Znth k_id948 bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bits (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_7_split_goal_1 :: "bool" where
  "solver_return_wit_7_split_goal_1 \<equiv>
    (\<forall> (bits::(int list)) (n::int) (r::int).
      (((r * r) ~= n) \<longrightarrow>
      (((r + 1) * (r + 1)) > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (0 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) <= n) \<longrightarrow>
      (Spec bits (0::int))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id953::int. (((0 <= y_id953) & (y_id953 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id953 = 0)) | (y_id953 = (r - 1))) & ((Znth ((i * r) + y_id953) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id953 ~= 0)) & (y_id953 ~= (r - 1))) & ((Znth ((i * r) + y_id953) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j = 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id954::int. (((0 <= k_id954) & (k_id954 < n)) \<longrightarrow> (((Znth k_id954 bits 0) = 48) | ((Znth k_id954 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id955::int. (\<forall> y_id956::int. (((((0 <= x_id955) & (x_id955 < i)) & (0 <= y_id956)) & (y_id956 < r)) \<longrightarrow> ((((((x_id955 = 0) | (x_id955 = (r - 1))) | (y_id956 = 0)) | (y_id956 = (r - 1))) & ((Znth ((x_id955 * r) + y_id956) bits 0) = 49)) | (((((x_id955 ~= 0) & (x_id955 ~= (r - 1))) & (y_id956 ~= 0)) & (y_id956 ~= (r - 1))) & ((Znth ((x_id955 * r) + y_id956) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id957::int. (((0 <= y_id957) & (y_id957 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id957 = 0)) | (y_id957 = (r - 1))) & ((Znth ((i * r) + y_id957) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id957 ~= 0)) & (y_id957 ~= (r - 1))) & ((Znth ((i * r) + y_id957) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (store_char (s + (((i * r) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth ((i * r) + j) bits 0))
  ** (CharArray.missing_i s ((i * r) + j) (0::int) n bits)))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id961::int. (((0 <= y_id961) & (y_id961 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id961 = 0)) | (y_id961 = (r - 1))) & ((Znth ((i * r) + y_id961) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id961 ~= 0)) & (y_id961 ~= (r - 1))) & ((Znth ((i * r) + y_id961) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i = 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id962::int. (((0 <= k_id962) & (k_id962 < n)) \<longrightarrow> (((Znth k_id962 bits 0) = 48) | ((Znth k_id962 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id963::int. (\<forall> y_id964::int. (((((0 <= x_id963) & (x_id963 < i)) & (0 <= y_id964)) & (y_id964 < r)) \<longrightarrow> ((((((x_id963 = 0) | (x_id963 = (r - 1))) | (y_id964 = 0)) | (y_id964 = (r - 1))) & ((Znth ((x_id963 * r) + y_id964) bits 0) = 49)) | (((((x_id963 ~= 0) & (x_id963 ~= (r - 1))) & (y_id964 ~= 0)) & (y_id964 ~= (r - 1))) & ((Znth ((x_id963 * r) + y_id964) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id965::int. (((0 <= y_id965) & (y_id965 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id965 = 0)) | (y_id965 = (r - 1))) & ((Znth ((i * r) + y_id965) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id965 ~= 0)) & (y_id965 ~= (r - 1))) & ((Znth ((i * r) + y_id965) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (store_char (s + (((i * r) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth ((i * r) + j) bits 0))
  ** (CharArray.missing_i s ((i * r) + j) (0::int) n bits)))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (i = (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id969::int. (((0 <= y_id969) & (y_id969 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id969 = 0)) | (y_id969 = (r - 1))) & ((Znth ((i * r) + y_id969) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id969 ~= 0)) & (y_id969 ~= (r - 1))) & ((Znth ((i * r) + y_id969) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(i = (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id970::int. (((0 <= k_id970) & (k_id970 < n)) \<longrightarrow> (((Znth k_id970 bits 0) = 48) | ((Znth k_id970 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id971::int. (\<forall> y_id972::int. (((((0 <= x_id971) & (x_id971 < i)) & (0 <= y_id972)) & (y_id972 < r)) \<longrightarrow> ((((((x_id971 = 0) | (x_id971 = (r - 1))) | (y_id972 = 0)) | (y_id972 = (r - 1))) & ((Znth ((x_id971 * r) + y_id972) bits 0) = 49)) | (((((x_id971 ~= 0) & (x_id971 ~= (r - 1))) & (y_id972 ~= 0)) & (y_id972 ~= (r - 1))) & ((Znth ((x_id971 * r) + y_id972) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id973::int. (((0 <= y_id973) & (y_id973 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id973 = 0)) | (y_id973 = (r - 1))) & ((Znth ((i * r) + y_id973) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id973 ~= 0)) & (y_id973 ~= (r - 1))) & ((Znth ((i * r) + y_id973) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (store_char (s + (((i * r) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth ((i * r) + j) bits 0))
  ** (CharArray.missing_i s ((i * r) + j) (0::int) n bits)))))"

abbreviation solver_partial_solve_wit_4 :: "bool" where
  "solver_partial_solve_wit_4 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (j = (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id977::int. (((0 <= y_id977) & (y_id977 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id977 = 0)) | (y_id977 = (r - 1))) & ((Znth ((i * r) + y_id977) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id977 ~= 0)) & (y_id977 ~= (r - 1))) & ((Znth ((i * r) + y_id977) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j = (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id978::int. (((0 <= k_id978) & (k_id978 < n)) \<longrightarrow> (((Znth k_id978 bits 0) = 48) | ((Znth k_id978 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id979::int. (\<forall> y_id980::int. (((((0 <= x_id979) & (x_id979 < i)) & (0 <= y_id980)) & (y_id980 < r)) \<longrightarrow> ((((((x_id979 = 0) | (x_id979 = (r - 1))) | (y_id980 = 0)) | (y_id980 = (r - 1))) & ((Znth ((x_id979 * r) + y_id980) bits 0) = 49)) | (((((x_id979 ~= 0) & (x_id979 ~= (r - 1))) & (y_id980 ~= 0)) & (y_id980 ~= (r - 1))) & ((Znth ((x_id979 * r) + y_id980) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id981::int. (((0 <= y_id981) & (y_id981 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id981 = 0)) | (y_id981 = (r - 1))) & ((Znth ((i * r) + y_id981) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id981 ~= 0)) & (y_id981 ~= (r - 1))) & ((Znth ((i * r) + y_id981) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (store_char (s + (((i * r) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth ((i * r) + j) bits 0))
  ** (CharArray.missing_i s ((i * r) + j) (0::int) n bits)))))"

abbreviation solver_partial_solve_wit_5 :: "bool" where
  "solver_partial_solve_wit_5 \<equiv>
    (\<forall> (bits::(int list)) (s::int) (n::int) (r::int) (i::int) (j::int).
      ((0 <= ((i * r) + j)) \<longrightarrow>
      (((i * r) + j) < n) \<longrightarrow>
      (0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (j ~= (r - 1)) \<longrightarrow>
      (j ~= 0) \<longrightarrow>
      (i ~= (r - 1)) \<longrightarrow>
      (i ~= 0) \<longrightarrow>
      (j < r) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      ((Zlength bits) = n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> (((Znth k bits 0) = 48) | ((Znth k bits 0) = 49)))) \<longrightarrow>
      (Pre bits) \<longrightarrow>
      (1 <= r) \<longrightarrow>
      (r <= 447) \<longrightarrow>
      ((r * r) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < r) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= r) \<longrightarrow>
      (\<forall> x::int. (\<forall> y::int. (((((0 <= x) & (x < i)) & (0 <= y)) & (y < r)) \<longrightarrow> ((((((x = 0) | (x = (r - 1))) | (y = 0)) | (y = (r - 1))) & ((Znth ((x * r) + y) bits 0) = 49)) | (((((x ~= 0) & (x ~= (r - 1))) & (y ~= 0)) & (y ~= (r - 1))) & ((Znth ((x * r) + y) bits 0) = 48)))))) \<longrightarrow>
      (\<forall> y_id985::int. (((0 <= y_id985) & (y_id985 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id985 = 0)) | (y_id985 = (r - 1))) & ((Znth ((i * r) + y_id985) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id985 ~= 0)) & (y_id985 ~= (r - 1))) & ((Znth ((i * r) + y_id985) bits 0) = 48))))) \<longrightarrow>
      ((  (CharArray.full s n bits)) |-- (  \<lceil>(0 <= ((i * r) + j))\<rceil>\<^sub>p &&
  \<lceil>(((i * r) + j) < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(j ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(j ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i ~= (r - 1))\<rceil>\<^sub>p &&
  \<lceil>(i ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < r)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bits) = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id986::int. (((0 <= k_id986) & (k_id986 < n)) \<longrightarrow> (((Znth k_id986 bits 0) = 48) | ((Znth k_id986 bits 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bits)\<rceil>\<^sub>p &&
  \<lceil>(1 <= r)\<rceil>\<^sub>p &&
  \<lceil>(r <= 447)\<rceil>\<^sub>p &&
  \<lceil>((r * r) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < r)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= r)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id987::int. (\<forall> y_id988::int. (((((0 <= x_id987) & (x_id987 < i)) & (0 <= y_id988)) & (y_id988 < r)) \<longrightarrow> ((((((x_id987 = 0) | (x_id987 = (r - 1))) | (y_id988 = 0)) | (y_id988 = (r - 1))) & ((Znth ((x_id987 * r) + y_id988) bits 0) = 49)) | (((((x_id987 ~= 0) & (x_id987 ~= (r - 1))) & (y_id988 ~= 0)) & (y_id988 ~= (r - 1))) & ((Znth ((x_id987 * r) + y_id988) bits 0) = 48))))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> y_id989::int. (((0 <= y_id989) & (y_id989 < j)) \<longrightarrow> ((((((i = 0) | (i = (r - 1))) | (y_id989 = 0)) | (y_id989 = (r - 1))) & ((Znth ((i * r) + y_id989) bits 0) = 49)) | (((((i ~= 0) & (i ~= (r - 1))) & (y_id989 ~= 0)) & (y_id989 ~= (r - 1))) & ((Znth ((i * r) + y_id989) bits 0) = 48)))))\<rceil>\<^sub>p
  &&  (store_char (s + (((i * r) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth ((i * r) + j) bits 0))
  ** (CharArray.missing_i s ((i * r) + j) (0::int) n bits)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "Spec", "INT_MIN", "INT_MAX", "CharArray.full", "Pre", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P004_2008B_square_or_not_goal_Operations 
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
  and proof_of_solver_safety_wit_18: "solver_safety_wit_18"
  and proof_of_solver_safety_wit_19: "solver_safety_wit_19"
  and proof_of_solver_safety_wit_20: "solver_safety_wit_20"
  and proof_of_solver_safety_wit_21: "solver_safety_wit_21"
  and proof_of_solver_safety_wit_22: "solver_safety_wit_22"
  and proof_of_solver_safety_wit_23: "solver_safety_wit_23"
  and proof_of_solver_safety_wit_24: "solver_safety_wit_24"
  and proof_of_solver_safety_wit_25: "solver_safety_wit_25"
  and proof_of_solver_safety_wit_26: "solver_safety_wit_26"
  and proof_of_solver_safety_wit_27: "solver_safety_wit_27"
  and proof_of_solver_safety_wit_28: "solver_safety_wit_28"
  and proof_of_solver_safety_wit_29: "solver_safety_wit_29"
  and proof_of_solver_safety_wit_30: "solver_safety_wit_30"
  and proof_of_solver_safety_wit_31: "solver_safety_wit_31"
  and proof_of_solver_safety_wit_32: "solver_safety_wit_32"
  and proof_of_solver_safety_wit_33: "solver_safety_wit_33"
  and proof_of_solver_safety_wit_34: "solver_safety_wit_34"
  and proof_of_solver_safety_wit_35: "solver_safety_wit_35"
  and proof_of_solver_safety_wit_36: "solver_safety_wit_36"
  and proof_of_solver_safety_wit_37: "solver_safety_wit_37"
  and proof_of_solver_safety_wit_38: "solver_safety_wit_38"
  and proof_of_solver_safety_wit_39: "solver_safety_wit_39"
  and proof_of_solver_safety_wit_40: "solver_safety_wit_40"
  and proof_of_solver_safety_wit_41: "solver_safety_wit_41"
  and proof_of_solver_safety_wit_42: "solver_safety_wit_42"
  and proof_of_solver_safety_wit_43: "solver_safety_wit_43"
  and proof_of_solver_safety_wit_44: "solver_safety_wit_44"
  and proof_of_solver_safety_wit_45: "solver_safety_wit_45"
  and proof_of_solver_safety_wit_46: "solver_safety_wit_46"
  and proof_of_solver_safety_wit_47: "solver_safety_wit_47"
  and proof_of_solver_safety_wit_48: "solver_safety_wit_48"
  and proof_of_solver_safety_wit_49: "solver_safety_wit_49"
  and proof_of_solver_safety_wit_50: "solver_safety_wit_50"
  and proof_of_solver_safety_wit_51: "solver_safety_wit_51"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_entail_wit_3: "solver_entail_wit_3"
  and proof_of_solver_entail_wit_4: "solver_entail_wit_4"
  and proof_of_solver_entail_wit_5_1: "solver_entail_wit_5_1"
  and proof_of_solver_entail_wit_5_2: "solver_entail_wit_5_2"
  and proof_of_solver_entail_wit_5_3: "solver_entail_wit_5_3"
  and proof_of_solver_entail_wit_5_4: "solver_entail_wit_5_4"
  and proof_of_solver_entail_wit_5_5: "solver_entail_wit_5_5"
  and proof_of_solver_entail_wit_6: "solver_entail_wit_6"
  and proof_of_solver_entail_wit_7_1: "solver_entail_wit_7_1"
  and proof_of_solver_entail_wit_7_2: "solver_entail_wit_7_2"
  and proof_of_solver_entail_wit_7_3: "solver_entail_wit_7_3"
  and proof_of_solver_entail_wit_7_4: "solver_entail_wit_7_4"
  and proof_of_solver_entail_wit_7_5: "solver_entail_wit_7_5"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_return_wit_3: "solver_return_wit_3"
  and proof_of_solver_return_wit_4: "solver_return_wit_4"
  and proof_of_solver_return_wit_5: "solver_return_wit_5"
  and proof_of_solver_return_wit_6: "solver_return_wit_6"
  and proof_of_solver_return_wit_7: "solver_return_wit_7"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"
  and proof_of_solver_partial_solve_wit_4: "solver_partial_solve_wit_4"
  and proof_of_solver_partial_solve_wit_5: "solver_partial_solve_wit_5"

end
