theory sieve_of_eratosthenes_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "sieve_of_eratosthenes_lib"
begin

named_theorems sieve_of_eratosthenes_goal_vc_proofs "Primary VC proofs"

locale sieve_of_eratosthenes_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solve_safety_wit_1 :: "bool" where
  "solve_safety_wit_1 \<equiv>
    (\<forall> (initial::(int list)) (n::int) (f::int).
      ((2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      ((Zlength initial) = n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** (IntArray.seg f (1::int) (n + 1) initial)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_2 :: "bool" where
  "solve_safety_wit_2 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.seg f (1::int) (n + 1) current)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_3 :: "bool" where
  "solve_safety_wit_3 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) (replace_Znth (i - 1) (1::int) current :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_4 :: "bool" where
  "solve_safety_wit_4 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) (replace_Znth (i - 1) (1::int) current :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_5 :: "bool" where
  "solve_safety_wit_5 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.seg f (1::int) (n + 1) current)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_6 :: "bool" where
  "solve_safety_wit_6 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.seg f (1::int) (n + 1) current)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_7 :: "bool" where
  "solve_safety_wit_7 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) (replace_Znth ((1::int) - 1) (0::int) current :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_8 :: "bool" where
  "solve_safety_wit_8 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) (replace_Znth ((1::int) - 1) (0::int) current :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_9 :: "bool" where
  "solve_safety_wit_9 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** (IntArray.seg f (1::int) (n + 1) (replace_Znth ((2::int) - 1) (1::int) (replace_Znth ((1::int) - 1) (0::int) current :: (int list)) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_10 :: "bool" where
  "solve_safety_wit_10 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveStage n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) current)
  ** ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_11 :: "bool" where
  "solve_safety_wit_11 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      (((Znth (i - 1) current 0) = 1) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveStage n i current) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** (IntArray.seg f (1::int) (n + 1) current)
  ** ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>((i * 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i * 2))\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_12 :: "bool" where
  "solve_safety_wit_12 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      (((Znth (i - 1) current 0) = 1) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveStage n i current) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** (IntArray.seg f (1::int) (n + 1) current)
  ** ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_13 :: "bool" where
  "solve_safety_wit_13 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int) (j::int).
      ((j <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((2 * i) <= j) \<longrightarrow>
      (j <= (n + i)) \<longrightarrow>
      (SieveMarkState n i j current) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.seg f (1::int) (n + 1) current)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_14 :: "bool" where
  "solve_safety_wit_14 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int) (j::int).
      ((j <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((2 * i) <= j) \<longrightarrow>
      (j <= (n + i)) \<longrightarrow>
      (SieveMarkState n i j current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) (replace_Znth (j - 1) (0::int) current :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)) |-- (  \<lceil>((j + i) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + i))\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_15 :: "bool" where
  "solve_safety_wit_15 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int) (j::int).
      ((j > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((2 * i) <= j) \<longrightarrow>
      (j <= (n + i)) \<longrightarrow>
      (SieveMarkState n i j current) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.seg f (1::int) (n + 1) current)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_16 :: "bool" where
  "solve_safety_wit_16 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int) (j::int).
      ((j > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((2 * i) <= j) \<longrightarrow>
      (j <= (n + i)) \<longrightarrow>
      (SieveMarkState n i j current) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.seg f (1::int) (n + 1) current)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_17 :: "bool" where
  "solve_safety_wit_17 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      (((Znth (i - 1) current 0) ~= 1) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveStage n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) current)
  ** ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solve_safety_wit_18 :: "bool" where
  "solve_safety_wit_18 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      (((Znth (i - 1) current 0) ~= 1) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveStage n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) current)
  ** ((cenv_variable_address qcp_selected_env ''f'') # PTR |-> f)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solve_entail_wit_1 :: "bool" where
  "solve_entail_wit_1 \<equiv>
    (
(\<forall> (initial::(int list)) (n::int) (f::int).
      ((2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      ((Zlength initial) = n) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) initial)) |-- (  EX current::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(SieveInitPrefix n (1::int) current)\<rceil>\<^sub>p
  &&  (IntArray.seg f (1::int) (n + 1) current)))))) \<or>
(
(\<forall> (initial::(int list)) (n::int).
      ((2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      ((Zlength initial) = n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SieveInitPrefix n (1::int) initial)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solve_entail_wit_1_split_goal_1 :: "bool" where
  "solve_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (initial::(int list)) (n::int).
      ((2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      ((Zlength initial) = n) \<longrightarrow>
      (SieveInitPrefix n (1::int) initial)))"

abbreviation solve_entail_wit_2 :: "bool" where
  "solve_entail_wit_2 \<equiv>
    (
(\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) (replace_Znth (i - 1) (1::int) current :: (int list)))) |-- (  EX current_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(SieveInitPrefix n (i + 1) current_2)\<rceil>\<^sub>p
  &&  (IntArray.seg f (1::int) (n + 1) current_2)))))) \<or>
(
(\<forall> (n::int) (current::(int list)) (i::int).
      ((i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SieveInitPrefix n (i + 1) (replace_Znth (i - 1) (1::int) current :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solve_entail_wit_2_split_goal_1 :: "bool" where
  "solve_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (n::int) (current::(int list)) (i::int).
      ((i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      (SieveInitPrefix n (i + 1) (replace_Znth (i - 1) (1::int) current :: (int list)))))"

abbreviation solve_entail_wit_3 :: "bool" where
  "solve_entail_wit_3 \<equiv>
    (
(\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) (replace_Znth ((2::int) - 1) (1::int) (replace_Znth ((1::int) - 1) (0::int) current :: (int list)) :: (int list)))) |-- (  EX current_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>((2::int) <= 2)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(SieveStage n (2::int) current_2)\<rceil>\<^sub>p
  &&  (IntArray.seg f (1::int) (n + 1) current_2)))))) \<or>
(
(\<forall> (n::int) (current::(int list)) (i::int).
      ((i > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SieveStage n (2::int) (replace_Znth ((2::int) - 1) (1::int) (replace_Znth ((1::int) - 1) (0::int) current :: (int list)) :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solve_entail_wit_3_split_goal_1 :: "bool" where
  "solve_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (n::int) (current::(int list)) (i::int).
      ((i > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      (SieveStage n (2::int) (replace_Znth ((2::int) - 1) (1::int) (replace_Znth ((1::int) - 1) (0::int) current :: (int list)) :: (int list)))))"

abbreviation solve_entail_wit_4 :: "bool" where
  "solve_entail_wit_4 \<equiv>
    (
(\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      (((Znth (i - 1) current 0) = 1) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveStage n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) current)) |-- (  EX current_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((2 * i) <= (i * 2))\<rceil>\<^sub>p &&
  \<lceil>((i * 2) <= (n + i))\<rceil>\<^sub>p &&
  \<lceil>(SieveMarkState n i (i * 2) current_2)\<rceil>\<^sub>p
  &&  (IntArray.seg f (1::int) (n + 1) current_2)))))) \<or>
(
(\<forall> (n::int) (current::(int list)) (i::int).
      (((Znth (i - 1) current 0) = 1) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveStage n i current) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SieveMarkState n i (i * 2) current)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solve_entail_wit_4_split_goal_1 :: "bool" where
  "solve_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (n::int) (current::(int list)) (i::int).
      (((Znth (i - 1) current 0) = 1) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveStage n i current) \<longrightarrow>
      (SieveMarkState n i (i * 2) current)))"

abbreviation solve_entail_wit_5 :: "bool" where
  "solve_entail_wit_5 \<equiv>
    (
(\<forall> (n::int) (f::int) (current::(int list)) (i::int) (j::int).
      ((j <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((2 * i) <= j) \<longrightarrow>
      (j <= (n + i)) \<longrightarrow>
      (SieveMarkState n i j current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) (replace_Znth (j - 1) (0::int) current :: (int list)))) |-- (  EX current_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((2 * i) <= (j + i))\<rceil>\<^sub>p &&
  \<lceil>((j + i) <= (n + i))\<rceil>\<^sub>p &&
  \<lceil>(SieveMarkState n i (j + i) current_2)\<rceil>\<^sub>p
  &&  (IntArray.seg f (1::int) (n + 1) current_2)))))) \<or>
(
(\<forall> (n::int) (current::(int list)) (i::int) (j::int).
      ((j <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((2 * i) <= j) \<longrightarrow>
      (j <= (n + i)) \<longrightarrow>
      (SieveMarkState n i j current) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SieveMarkState n i (j + i) (replace_Znth (j - 1) (0::int) current :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solve_entail_wit_5_split_goal_1 :: "bool" where
  "solve_entail_wit_5_split_goal_1 \<equiv>
    (\<forall> (n::int) (current::(int list)) (i::int) (j::int).
      ((j <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((2 * i) <= j) \<longrightarrow>
      (j <= (n + i)) \<longrightarrow>
      (SieveMarkState n i j current) \<longrightarrow>
      (SieveMarkState n i (j + i) (replace_Znth (j - 1) (0::int) current :: (int list)))))"

abbreviation solve_entail_wit_6_1 :: "bool" where
  "solve_entail_wit_6_1 \<equiv>
    (
(\<forall> (n::int) (f::int) (current::(int list)) (i::int) (j::int).
      ((j > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((2 * i) <= j) \<longrightarrow>
      (j <= (n + i)) \<longrightarrow>
      (SieveMarkState n i j current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) current)) |-- (  EX current_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(SieveStage n (i + 1) current_2)\<rceil>\<^sub>p
  &&  (IntArray.seg f (1::int) (n + 1) current_2)))))) \<or>
(
(\<forall> (n::int) (current::(int list)) (i::int) (j::int).
      ((j > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((2 * i) <= j) \<longrightarrow>
      (j <= (n + i)) \<longrightarrow>
      (SieveMarkState n i j current) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SieveStage n (i + 1) current)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solve_entail_wit_6_1_split_goal_1 :: "bool" where
  "solve_entail_wit_6_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (current::(int list)) (i::int) (j::int).
      ((j > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((2 * i) <= j) \<longrightarrow>
      (j <= (n + i)) \<longrightarrow>
      (SieveMarkState n i j current) \<longrightarrow>
      (SieveStage n (i + 1) current)))"

abbreviation solve_entail_wit_6_2 :: "bool" where
  "solve_entail_wit_6_2 \<equiv>
    (
(\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      (((Znth (i - 1) current 0) ~= 1) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveStage n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) current)) |-- (  EX current_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(SieveStage n (i + 1) current_2)\<rceil>\<^sub>p
  &&  (IntArray.seg f (1::int) (n + 1) current_2)))))) \<or>
(
(\<forall> (n::int) (current::(int list)) (i::int).
      (((Znth (i - 1) current 0) ~= 1) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveStage n i current) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SieveStage n (i + 1) current)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solve_entail_wit_6_2_split_goal_1 :: "bool" where
  "solve_entail_wit_6_2_split_goal_1 \<equiv>
    (\<forall> (n::int) (current::(int list)) (i::int).
      (((Znth (i - 1) current 0) ~= 1) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveStage n i current) \<longrightarrow>
      (SieveStage n (i + 1) current)))"

abbreviation solve_return_wit_1 :: "bool" where
  "solve_return_wit_1 \<equiv>
    (
(\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveStage n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) current)) |-- (  EX result::(int list).
  \<lceil>(PrimeIndicatorList n result)\<rceil>\<^sub>p
  &&  (IntArray.seg f (1::int) (n + 1) result)))))) \<or>
(
(\<forall> (n::int) (current::(int list)) (i::int).
      ((i > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveStage n i current) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(PrimeIndicatorList n current)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solve_return_wit_1_split_goal_1 :: "bool" where
  "solve_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (current::(int list)) (i::int).
      ((i > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveStage n i current) \<longrightarrow>
      (PrimeIndicatorList n current)))"

abbreviation solve_partial_solve_wit_1 :: "bool" where
  "solve_partial_solve_wit_1 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) current)) |-- (  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(SieveInitPrefix n i current)\<rceil>\<^sub>p
  &&  ((f + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i f i (1::int) (n + 1) current)))))"

abbreviation solve_partial_solve_wit_2 :: "bool" where
  "solve_partial_solve_wit_2 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) current)) |-- (  \<lceil>(i > n)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(SieveInitPrefix n i current)\<rceil>\<^sub>p
  &&  ((f + (1 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i f (1::int) (1::int) (n + 1) current)))))"

abbreviation solve_partial_solve_wit_3 :: "bool" where
  "solve_partial_solve_wit_3 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i > n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveInitPrefix n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) (replace_Znth ((1::int) - 1) (0::int) current :: (int list)))) |-- (  \<lceil>(i > n)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(SieveInitPrefix n i current)\<rceil>\<^sub>p
  &&  ((f + (2 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i f (2::int) (1::int) (n + 1) (replace_Znth ((1::int) - 1) (0::int) current :: (int list)))))))"

abbreviation solve_partial_solve_wit_4 :: "bool" where
  "solve_partial_solve_wit_4 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int).
      ((i <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= (n + 1)) \<longrightarrow>
      (SieveStage n i current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) current)) |-- (  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(SieveStage n i current)\<rceil>\<^sub>p
  &&  ((f + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (i - 1) current 0))
  ** (IntArray.missing_i f i (1::int) (n + 1) current)))))"

abbreviation solve_partial_solve_wit_5 :: "bool" where
  "solve_partial_solve_wit_5 \<equiv>
    (\<forall> (n::int) (f::int) (current::(int list)) (i::int) (j::int).
      ((j <= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 1000000000) \<longrightarrow>
      (2 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((2 * i) <= j) \<longrightarrow>
      (j <= (n + i)) \<longrightarrow>
      (SieveMarkState n i j current) \<longrightarrow>
      ((  (IntArray.seg f (1::int) (n + 1) current)) |-- (  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((2 * i) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (n + i))\<rceil>\<^sub>p &&
  \<lceil>(SieveMarkState n i j current)\<rceil>\<^sub>p
  &&  ((f + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i f j (1::int) (n + 1) current)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "PrimeIndicatorList", "SieveMarkState", "SieveStage", "replace_Znth", "SieveInitPrefix", "IntArray.seg", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + sieve_of_eratosthenes_goal_Operations 
+
  assumes proof_of_solve_safety_wit_1: "solve_safety_wit_1"
  and proof_of_solve_safety_wit_2: "solve_safety_wit_2"
  and proof_of_solve_safety_wit_3: "solve_safety_wit_3"
  and proof_of_solve_safety_wit_4: "solve_safety_wit_4"
  and proof_of_solve_safety_wit_5: "solve_safety_wit_5"
  and proof_of_solve_safety_wit_6: "solve_safety_wit_6"
  and proof_of_solve_safety_wit_7: "solve_safety_wit_7"
  and proof_of_solve_safety_wit_8: "solve_safety_wit_8"
  and proof_of_solve_safety_wit_9: "solve_safety_wit_9"
  and proof_of_solve_safety_wit_10: "solve_safety_wit_10"
  and proof_of_solve_safety_wit_11: "solve_safety_wit_11"
  and proof_of_solve_safety_wit_12: "solve_safety_wit_12"
  and proof_of_solve_safety_wit_13: "solve_safety_wit_13"
  and proof_of_solve_safety_wit_14: "solve_safety_wit_14"
  and proof_of_solve_safety_wit_15: "solve_safety_wit_15"
  and proof_of_solve_safety_wit_16: "solve_safety_wit_16"
  and proof_of_solve_safety_wit_17: "solve_safety_wit_17"
  and proof_of_solve_safety_wit_18: "solve_safety_wit_18"
  and proof_of_solve_entail_wit_1: "solve_entail_wit_1"
  and proof_of_solve_entail_wit_2: "solve_entail_wit_2"
  and proof_of_solve_entail_wit_3: "solve_entail_wit_3"
  and proof_of_solve_entail_wit_4: "solve_entail_wit_4"
  and proof_of_solve_entail_wit_5: "solve_entail_wit_5"
  and proof_of_solve_entail_wit_6_1: "solve_entail_wit_6_1"
  and proof_of_solve_entail_wit_6_2: "solve_entail_wit_6_2"
  and proof_of_solve_return_wit_1: "solve_return_wit_1"
  and proof_of_solve_partial_solve_wit_1: "solve_partial_solve_wit_1"
  and proof_of_solve_partial_solve_wit_2: "solve_partial_solve_wit_2"
  and proof_of_solve_partial_solve_wit_3: "solve_partial_solve_wit_3"
  and proof_of_solve_partial_solve_wit_4: "solve_partial_solve_wit_4"
  and proof_of_solve_partial_solve_wit_5: "solve_partial_solve_wit_5"

end
