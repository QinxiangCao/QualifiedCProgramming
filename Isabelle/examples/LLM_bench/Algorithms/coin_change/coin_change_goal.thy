theory coin_change_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "coin_change_lib"
begin

named_theorems coin_change_goal_vc_proofs "Primary VC proofs"

locale coin_change_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all"), ("greater_eq", "Orderings.greater_eq")]\<close>

abbreviation coinChange_safety_wit_1 :: "bool" where
  "coinChange_safety_wit_1 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int).
      ((0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (Forall ((>=) INT_MAX :: (int => bool)) coins_l) \<longrightarrow>
      ((  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100001::int))
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** (IntArray.full coins coinsSize coins_l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_2 :: "bool" where
  "coinChange_safety_wit_2 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int).
      ((0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (Forall ((>=) INT_MAX :: (int => bool)) coins_l) \<longrightarrow>
      ((  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100001::int))
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** (IntArray.full coins coinsSize coins_l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_3 :: "bool" where
  "coinChange_safety_wit_3 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int).
      ((0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (Forall ((>=) INT_MAX :: (int => bool)) coins_l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** (((cenv_variable_address qcp_selected_env ''dp'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> 1)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (1::int) (100001::int))
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** (IntArray.full coins coinsSize coins_l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_4 :: "bool" where
  "coinChange_safety_wit_4 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (j::int).
      ((j <= amount) \<longrightarrow>
      (0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpPrefixZeroed dp_l j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) j dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') j (amount + 1))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_5 :: "bool" where
  "coinChange_safety_wit_5 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (j::int).
      ((j <= amount) \<longrightarrow>
      (0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpPrefixZeroed dp_l j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (j + 1) (dp_l @ ((0::int) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (j + 1) (amount + 1))
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_6 :: "bool" where
  "coinChange_safety_wit_6 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (j::int).
      ((j <= amount) \<longrightarrow>
      (0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpPrefixZeroed dp_l j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (j + 1) (dp_l @ ((0::int) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (j + 1) (amount + 1))
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_7 :: "bool" where
  "coinChange_safety_wit_7 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (j::int).
      ((j > amount) \<longrightarrow>
      (0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpPrefixZeroed dp_l j) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) j dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') j (amount + 1))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_8 :: "bool" where
  "coinChange_safety_wit_8 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      ((j <= amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''coin'') # INT |-> coin)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>((j - coin) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j - coin))\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_9 :: "bool" where
  "coinChange_safety_wit_9 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      ((j <= amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''coin'') # INT |-> coin)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_10 :: "bool" where
  "coinChange_safety_wit_10 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      (((Znth (j - coin) dp_l 0) ~= 0) \<longrightarrow>
      (j <= amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''coin'') # INT |-> coin)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_11 :: "bool" where
  "coinChange_safety_wit_11 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      (((Znth (j - coin) dp_l 0) ~= 0) \<longrightarrow>
      (j <= amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (replace_Znth j (1::int) dp_l :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''coin'') # INT |-> coin)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_12 :: "bool" where
  "coinChange_safety_wit_12 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      (((Znth (j - coin) dp_l 0) ~= 0) \<longrightarrow>
      (j <= amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (replace_Znth j (1::int) dp_l :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''coin'') # INT |-> coin)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_13 :: "bool" where
  "coinChange_safety_wit_13 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      (((Znth (j - coin) dp_l 0) = 0) \<longrightarrow>
      (j <= amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''coin'') # INT |-> coin)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_14 :: "bool" where
  "coinChange_safety_wit_14 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      (((Znth (j - coin) dp_l 0) = 0) \<longrightarrow>
      (j <= amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''coin'') # INT |-> coin)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_15 :: "bool" where
  "coinChange_safety_wit_15 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      ((j > amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_16 :: "bool" where
  "coinChange_safety_wit_16 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      ((j > amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_17 :: "bool" where
  "coinChange_safety_wit_17 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int).
      (((Znth i coins_l 0) > amount) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpReachableTable (sublist (0::int) i coins_l :: (int list)) dp_l (amount + 1)) \<longrightarrow>
      ((  (IntArray.full coins coinsSize coins_l)
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_18 :: "bool" where
  "coinChange_safety_wit_18 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int).
      (((Znth i coins_l 0) > amount) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpReachableTable (sublist (0::int) i coins_l :: (int list)) dp_l (amount + 1)) \<longrightarrow>
      ((  (IntArray.full coins coinsSize coins_l)
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_19 :: "bool" where
  "coinChange_safety_wit_19 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (res::int).
      ((0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_20 :: "bool" where
  "coinChange_safety_wit_20 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (res::int).
      ((res > 0) \<longrightarrow>
      (0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_21 :: "bool" where
  "coinChange_safety_wit_21 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (res::int).
      (((Znth res dp_l 0) = 0) \<longrightarrow>
      (res > 0) \<longrightarrow>
      (0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>((res - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (res - 1))\<rceil>\<^sub>p))))"

abbreviation coinChange_safety_wit_22 :: "bool" where
  "coinChange_safety_wit_22 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (res::int).
      (((Znth res dp_l 0) = 0) \<longrightarrow>
      (res > 0) \<longrightarrow>
      (0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** ((cenv_variable_address qcp_selected_env ''coins'') # PTR |-> coins)
  ** ((cenv_variable_address qcp_selected_env ''coinsSize'') # INT |-> coinsSize)
  ** ((cenv_variable_address qcp_selected_env ''amount'') # INT |-> amount)
  ** ((cenv_variable_address qcp_selected_env ''res'') # INT |-> res)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation coinChange_entail_wit_1 :: "bool" where
  "coinChange_entail_wit_1 \<equiv>
    (
(\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int).
      ((0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (Forall ((>=) INT_MAX :: (int => bool)) coins_l) \<longrightarrow>
      ((  (((cenv_variable_address qcp_selected_env ''dp'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> 1)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (1::int) (100001::int))
  ** (IntArray.full coins coinsSize coins_l)) |-- (  EX dp_l::(int list).
  \<lceil>(0 <= coinsSize)\<rceil>\<^sub>p &&
  \<lceil>(coinsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(amount <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (amount + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) coins_l)\<rceil>\<^sub>p &&
  \<lceil>(DpPrefixZeroed dp_l (1::int))\<rceil>\<^sub>p
  &&  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (1::int) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (1::int) (amount + 1))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))))))) \<or>
(
(\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int).
      ((1 <= INT_MAX) \<longrightarrow>
      (1 >= INT_MIN) \<longrightarrow>
      (0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (Forall ((>=) INT_MAX :: (int => bool)) coins_l) \<longrightarrow>
      ((  (((cenv_variable_address qcp_selected_env ''dp'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> 1)) |-- (  EX dp_l::(int list).
  \<lceil>(0 <= coinsSize)\<rceil>\<^sub>p &&
  \<lceil>(coinsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(amount <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (amount + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) coins_l)\<rceil>\<^sub>p &&
  \<lceil>(DpPrefixZeroed dp_l (1::int))\<rceil>\<^sub>p
  &&  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (1::int) dp_l))))))"

abbreviation coinChange_entail_wit_2 :: "bool" where
  "coinChange_entail_wit_2 \<equiv>
    (
(\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (j::int).
      ((j <= amount) \<longrightarrow>
      (0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpPrefixZeroed dp_l j) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (j + 1) (dp_l @ ((0::int) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (j + 1) (amount + 1))
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(0 <= coinsSize)\<rceil>\<^sub>p &&
  \<lceil>(coinsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(amount <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (amount + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) coins_l)\<rceil>\<^sub>p &&
  \<lceil>(DpPrefixZeroed dp_l_2 (j + 1))\<rceil>\<^sub>p
  &&  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (j + 1) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (j + 1) (amount + 1))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))))))) \<or>
(
(\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (j::int).
      ((j <= amount) \<longrightarrow>
      (0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpPrefixZeroed dp_l j) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(DpPrefixZeroed (dp_l @ ((0::int) # ([] :: int list))) (j + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation coinChange_entail_wit_2_split_goal_1 :: "bool" where
  "coinChange_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (j::int).
      ((j <= amount) \<longrightarrow>
      (0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpPrefixZeroed dp_l j) \<longrightarrow>
      (DpPrefixZeroed (dp_l @ ((0::int) # ([] :: int list))) (j + 1))))"

abbreviation coinChange_entail_wit_3 :: "bool" where
  "coinChange_entail_wit_3 \<equiv>
    (
(\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (j::int).
      ((j > amount) \<longrightarrow>
      (0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpPrefixZeroed dp_l j) \<longrightarrow>
      ((  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) j dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') j (amount + 1))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(coinsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= amount)\<rceil>\<^sub>p &&
  \<lceil>(amount <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= coinsSize)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) coins_l)\<rceil>\<^sub>p &&
  \<lceil>(DpReachableTable (sublist (0::int) (0::int) coins_l :: (int list)) dp_l_2 (amount + 1))\<rceil>\<^sub>p
  &&  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))))))) \<or>
(
(\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (j::int).
      ((j > amount) \<longrightarrow>
      (0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpPrefixZeroed dp_l j) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(DpReachableTable (sublist (0::int) (0::int) coins_l :: (int list)) dp_l (amount + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation coinChange_entail_wit_3_split_goal_1 :: "bool" where
  "coinChange_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (j::int).
      ((j > amount) \<longrightarrow>
      (0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpPrefixZeroed dp_l j) \<longrightarrow>
      (DpReachableTable (sublist (0::int) (0::int) coins_l :: (int list)) dp_l (amount + 1))))"

abbreviation coinChange_entail_wit_4 :: "bool" where
  "coinChange_entail_wit_4 \<equiv>
    (
(\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int).
      (((Znth i coins_l 0) <= amount) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpReachableTable (sublist (0::int) i coins_l :: (int list)) dp_l (amount + 1)) \<longrightarrow>
      ((  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(coinsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(amount <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < coinsSize)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) coins_l)\<rceil>\<^sub>p &&
  \<lceil>((Znth i coins_l 0) = (Znth i coins_l 0))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth i coins_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth i coins_l 0) <= amount)\<rceil>\<^sub>p &&
  \<lceil>((Znth i coins_l 0) <= (Znth i coins_l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth i coins_l 0) <= (amount + 1))\<rceil>\<^sub>p &&
  \<lceil>(DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) (Znth i coins_l 0) dp_l_2 (Znth i coins_l 0) amount)\<rceil>\<^sub>p
  &&  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))))))) \<or>
(
(\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int).
      (((Znth i coins_l 0) <= amount) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpReachableTable (sublist (0::int) i coins_l :: (int list)) dp_l (amount + 1)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) (Znth i coins_l 0) dp_l (Znth i coins_l 0) amount)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth i coins_l 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation coinChange_entail_wit_4_split_goal_1 :: "bool" where
  "coinChange_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int).
      (((Znth i coins_l 0) <= amount) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpReachableTable (sublist (0::int) i coins_l :: (int list)) dp_l (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) (Znth i coins_l 0) dp_l (Znth i coins_l 0) amount)))"

abbreviation coinChange_entail_wit_4_split_goal_2 :: "bool" where
  "coinChange_entail_wit_4_split_goal_2 \<equiv>
    (\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int).
      (((Znth i coins_l 0) <= amount) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpReachableTable (sublist (0::int) i coins_l :: (int list)) dp_l (amount + 1)) \<longrightarrow>
      (1 <= (Znth i coins_l 0))))"

abbreviation coinChange_entail_wit_5_1 :: "bool" where
  "coinChange_entail_wit_5_1 \<equiv>
    (
(\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      (((Znth (j - coin) dp_l 0) ~= 0) \<longrightarrow>
      (j <= amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (replace_Znth j (1::int) dp_l :: (int list)))
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(coinsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(amount <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < coinsSize)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) coins_l)\<rceil>\<^sub>p &&
  \<lceil>(coin = (Znth i coins_l 0))\<rceil>\<^sub>p &&
  \<lceil>(1 <= coin)\<rceil>\<^sub>p &&
  \<lceil>(coin <= amount)\<rceil>\<^sub>p &&
  \<lceil>(coin <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (amount + 1))\<rceil>\<^sub>p &&
  \<lceil>(DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l_2 (j + 1) amount)\<rceil>\<^sub>p
  &&  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))))))) \<or>
(
(\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      (((Znth (j - coin) dp_l 0) ~= 0) \<longrightarrow>
      (j <= amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin (replace_Znth j (1::int) dp_l :: (int list)) (j + 1) amount)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation coinChange_entail_wit_5_1_split_goal_1 :: "bool" where
  "coinChange_entail_wit_5_1_split_goal_1 \<equiv>
    (\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      (((Znth (j - coin) dp_l 0) ~= 0) \<longrightarrow>
      (j <= amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin (replace_Znth j (1::int) dp_l :: (int list)) (j + 1) amount)))"

abbreviation coinChange_entail_wit_5_2 :: "bool" where
  "coinChange_entail_wit_5_2 \<equiv>
    (
(\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      (((Znth (j - coin) dp_l 0) = 0) \<longrightarrow>
      (j <= amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(coinsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(amount <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < coinsSize)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) coins_l)\<rceil>\<^sub>p &&
  \<lceil>(coin = (Znth i coins_l 0))\<rceil>\<^sub>p &&
  \<lceil>(1 <= coin)\<rceil>\<^sub>p &&
  \<lceil>(coin <= amount)\<rceil>\<^sub>p &&
  \<lceil>(coin <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (amount + 1))\<rceil>\<^sub>p &&
  \<lceil>(DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l_2 (j + 1) amount)\<rceil>\<^sub>p
  &&  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))))))) \<or>
(
(\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      (((Znth (j - coin) dp_l 0) = 0) \<longrightarrow>
      (j <= amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l (j + 1) amount)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation coinChange_entail_wit_5_2_split_goal_1 :: "bool" where
  "coinChange_entail_wit_5_2_split_goal_1 \<equiv>
    (\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      (((Znth (j - coin) dp_l 0) = 0) \<longrightarrow>
      (j <= amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l (j + 1) amount)))"

abbreviation coinChange_entail_wit_6_1 :: "bool" where
  "coinChange_entail_wit_6_1 \<equiv>
    (
(\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      ((j > amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(coinsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= amount)\<rceil>\<^sub>p &&
  \<lceil>(amount <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= coinsSize)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) coins_l)\<rceil>\<^sub>p &&
  \<lceil>(DpReachableTable (sublist (0::int) (i + 1) coins_l :: (int list)) dp_l_2 (amount + 1))\<rceil>\<^sub>p
  &&  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))))))) \<or>
(
(\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      ((j > amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(DpReachableTable (sublist (0::int) (i + 1) coins_l :: (int list)) dp_l (amount + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation coinChange_entail_wit_6_1_split_goal_1 :: "bool" where
  "coinChange_entail_wit_6_1_split_goal_1 \<equiv>
    (\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      ((j > amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      (DpReachableTable (sublist (0::int) (i + 1) coins_l :: (int list)) dp_l (amount + 1))))"

abbreviation coinChange_entail_wit_6_2 :: "bool" where
  "coinChange_entail_wit_6_2 \<equiv>
    (
(\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int).
      (((Znth i coins_l 0) > amount) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpReachableTable (sublist (0::int) i coins_l :: (int list)) dp_l (amount + 1)) \<longrightarrow>
      ((  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(coinsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= amount)\<rceil>\<^sub>p &&
  \<lceil>(amount <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= coinsSize)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) coins_l)\<rceil>\<^sub>p &&
  \<lceil>(DpReachableTable (sublist (0::int) (i + 1) coins_l :: (int list)) dp_l_2 (amount + 1))\<rceil>\<^sub>p
  &&  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))))))) \<or>
(
(\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int).
      (((Znth i coins_l 0) > amount) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpReachableTable (sublist (0::int) i coins_l :: (int list)) dp_l (amount + 1)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(DpReachableTable (sublist (0::int) (i + 1) coins_l :: (int list)) dp_l (amount + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation coinChange_entail_wit_6_2_split_goal_1 :: "bool" where
  "coinChange_entail_wit_6_2_split_goal_1 \<equiv>
    (\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int).
      (((Znth i coins_l 0) > amount) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpReachableTable (sublist (0::int) i coins_l :: (int list)) dp_l (amount + 1)) \<longrightarrow>
      (DpReachableTable (sublist (0::int) (i + 1) coins_l :: (int list)) dp_l (amount + 1))))"

abbreviation coinChange_entail_wit_7 :: "bool" where
  "coinChange_entail_wit_7 \<equiv>
    (
(\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int).
      ((i >= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpReachableTable (sublist (0::int) i coins_l :: (int list)) dp_l (amount + 1)) \<longrightarrow>
      ((  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(0 <= amount)\<rceil>\<^sub>p &&
  \<lceil>(amount <= amount)\<rceil>\<^sub>p &&
  \<lceil>(DpReachableTable coins_l dp_l_2 (amount + 1))\<rceil>\<^sub>p &&
  \<lceil>(NoReachableAbove coins_l amount amount)\<rceil>\<^sub>p
  &&  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))))))) \<or>
(
(\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int).
      ((i >= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpReachableTable (sublist (0::int) i coins_l :: (int list)) dp_l (amount + 1)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(NoReachableAbove coins_l amount amount)\<rceil>\<^sub>p &&
  \<lceil>(DpReachableTable coins_l dp_l (amount + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation coinChange_entail_wit_7_split_goal_1 :: "bool" where
  "coinChange_entail_wit_7_split_goal_1 \<equiv>
    (\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int).
      ((i >= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpReachableTable (sublist (0::int) i coins_l :: (int list)) dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount amount)))"

abbreviation coinChange_entail_wit_7_split_goal_2 :: "bool" where
  "coinChange_entail_wit_7_split_goal_2 \<equiv>
    (\<forall> (coins_l::(int list)) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int).
      ((i >= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpReachableTable (sublist (0::int) i coins_l :: (int list)) dp_l (amount + 1)) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1))))"

abbreviation coinChange_entail_wit_8 :: "bool" where
  "coinChange_entail_wit_8 \<equiv>
    (
(\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (res::int).
      (((Znth res dp_l 0) = 0) \<longrightarrow>
      (res > 0) \<longrightarrow>
      (0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  EX dp_l_2::(int list).
  \<lceil>(0 <= (res - 1))\<rceil>\<^sub>p &&
  \<lceil>((res - 1) <= amount)\<rceil>\<^sub>p &&
  \<lceil>(DpReachableTable coins_l dp_l_2 (amount + 1))\<rceil>\<^sub>p &&
  \<lceil>(NoReachableAbove coins_l amount (res - 1))\<rceil>\<^sub>p
  &&  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))))))) \<or>
(
(\<forall> (coins_l::(int list)) (amount::int) (dp_l::(int list)) (res::int).
      (((Znth res dp_l 0) = 0) \<longrightarrow>
      (res > 0) \<longrightarrow>
      (0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(NoReachableAbove coins_l amount (res - 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation coinChange_entail_wit_8_split_goal_1 :: "bool" where
  "coinChange_entail_wit_8_split_goal_1 \<equiv>
    (\<forall> (coins_l::(int list)) (amount::int) (dp_l::(int list)) (res::int).
      (((Znth res dp_l 0) = 0) \<longrightarrow>
      (res > 0) \<longrightarrow>
      (0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      (NoReachableAbove coins_l amount (res - 1))))"

abbreviation coinChange_entail_wit_9_1 :: "bool" where
  "coinChange_entail_wit_9_1 \<equiv>
    (
(\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (res::int).
      ((res <= 0) \<longrightarrow>
      (0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      ((  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(MaxReachableAmount coins_l amount res)\<rceil>\<^sub>p
  &&  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100001::int))))))) \<or>
(
(\<forall> (coins_l::(int list)) (amount::int) (dp_l::(int list)) (res::int).
      ((res <= 0) \<longrightarrow>
      (0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(MaxReachableAmount coins_l amount res)\<rceil>\<^sub>p
  &&  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100001::int)))))))"

abbreviation coinChange_entail_wit_9_1_split_goal_1 :: "bool" where
  "coinChange_entail_wit_9_1_split_goal_1 \<equiv>
    (\<forall> (coins_l::(int list)) (amount::int) (dp_l::(int list)) (res::int).
      ((res <= 0) \<longrightarrow>
      (0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(MaxReachableAmount coins_l amount res)\<rceil>\<^sub>p))))"

abbreviation coinChange_entail_wit_9_1_split_goal_spatial :: "bool" where
  "coinChange_entail_wit_9_1_split_goal_spatial \<equiv>
    (\<forall> (coins_l::(int list)) (amount::int) (dp_l::(int list)) (res::int).
      ((res <= 0) \<longrightarrow>
      (0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100001::int))))))"

abbreviation coinChange_entail_wit_9_2 :: "bool" where
  "coinChange_entail_wit_9_2 \<equiv>
    (
(\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (res::int).
      (((Znth res dp_l 0) ~= 0) \<longrightarrow>
      (res > 0) \<longrightarrow>
      (0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(MaxReachableAmount coins_l amount res)\<rceil>\<^sub>p
  &&  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100001::int))))))) \<or>
(
(\<forall> (coins_l::(int list)) (amount::int) (dp_l::(int list)) (res::int).
      (((Znth res dp_l 0) ~= 0) \<longrightarrow>
      (res > 0) \<longrightarrow>
      (0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(MaxReachableAmount coins_l amount res)\<rceil>\<^sub>p
  &&  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100001::int)))))))"

abbreviation coinChange_entail_wit_9_2_split_goal_1 :: "bool" where
  "coinChange_entail_wit_9_2_split_goal_1 \<equiv>
    (\<forall> (coins_l::(int list)) (amount::int) (dp_l::(int list)) (res::int).
      (((Znth res dp_l 0) ~= 0) \<longrightarrow>
      (res > 0) \<longrightarrow>
      (0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(MaxReachableAmount coins_l amount res)\<rceil>\<^sub>p))))"

abbreviation coinChange_entail_wit_9_2_split_goal_spatial :: "bool" where
  "coinChange_entail_wit_9_2_split_goal_spatial \<equiv>
    (\<forall> (coins_l::(int list)) (amount::int) (dp_l::(int list)) (res::int).
      (((Znth res dp_l 0) ~= 0) \<longrightarrow>
      (res > 0) \<longrightarrow>
      (0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100001::int))))))"

abbreviation coinChange_return_wit_1 :: "bool" where
  "coinChange_return_wit_1 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (res::int).
      ((MaxReachableAmount coins_l amount res) \<longrightarrow>
      ((  (IntArray.full coins coinsSize coins_l)) |-- (  \<lceil>(MaxReachableAmount coins_l amount res)\<rceil>\<^sub>p
  &&  (IntArray.full coins coinsSize coins_l)))))"

abbreviation coinChange_partial_solve_wit_1 :: "bool" where
  "coinChange_partial_solve_wit_1 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int).
      ((0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (Forall ((>=) INT_MAX :: (int => bool)) coins_l) \<longrightarrow>
      ((  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100001::int))
  ** (IntArray.full coins coinsSize coins_l)) |-- (  \<lceil>(0 <= coinsSize)\<rceil>\<^sub>p &&
  \<lceil>(coinsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= amount)\<rceil>\<^sub>p &&
  \<lceil>(amount <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) coins_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) INT_MAX :: (int => bool)) coins_l)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (1::int) (100001::int))
  ** (IntArray.full coins coinsSize coins_l)))))"

abbreviation coinChange_partial_solve_wit_2 :: "bool" where
  "coinChange_partial_solve_wit_2 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (j::int).
      ((j <= amount) \<longrightarrow>
      (0 <= coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpPrefixZeroed dp_l j) \<longrightarrow>
      ((  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) j dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') j (amount + 1))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(j <= amount)\<rceil>\<^sub>p &&
  \<lceil>(0 <= coinsSize)\<rceil>\<^sub>p &&
  \<lceil>(coinsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(amount <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (amount + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) coins_l)\<rceil>\<^sub>p &&
  \<lceil>(DpPrefixZeroed dp_l j)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (j + 1) (amount + 1))
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) j dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))))))"

abbreviation coinChange_partial_solve_wit_3 :: "bool" where
  "coinChange_partial_solve_wit_3 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int).
      ((i < coinsSize) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (0 <= amount) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (DpReachableTable (sublist (0::int) i coins_l :: (int list)) dp_l (amount + 1)) \<longrightarrow>
      ((  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(i < coinsSize)\<rceil>\<^sub>p &&
  \<lceil>(coinsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= amount)\<rceil>\<^sub>p &&
  \<lceil>(amount <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= coinsSize)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) coins_l)\<rceil>\<^sub>p &&
  \<lceil>(DpReachableTable (sublist (0::int) i coins_l :: (int list)) dp_l (amount + 1))\<rceil>\<^sub>p
  &&  ((coins + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i coins_l 0))
  ** (IntArray.missing_i coins i (0::int) coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))))))"

abbreviation coinChange_partial_solve_wit_4 :: "bool" where
  "coinChange_partial_solve_wit_4 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      ((j <= amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(j <= amount)\<rceil>\<^sub>p &&
  \<lceil>(coinsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(amount <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < coinsSize)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) coins_l)\<rceil>\<^sub>p &&
  \<lceil>(coin = (Znth i coins_l 0))\<rceil>\<^sub>p &&
  \<lceil>(1 <= coin)\<rceil>\<^sub>p &&
  \<lceil>(coin <= amount)\<rceil>\<^sub>p &&
  \<lceil>(coin <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (amount + 1))\<rceil>\<^sub>p &&
  \<lceil>(DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + ((j - coin) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (j - coin) dp_l 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''dp'') (j - coin) (0::int) (amount + 1) dp_l)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))))))"

abbreviation coinChange_partial_solve_wit_5 :: "bool" where
  "coinChange_partial_solve_wit_5 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (i::int) (coin::int) (j::int).
      (((Znth (j - coin) dp_l 0) ~= 0) \<longrightarrow>
      (j <= amount) \<longrightarrow>
      (coinsSize <= 100000) \<longrightarrow>
      (amount <= 100000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < coinsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) coins_l) \<longrightarrow>
      (coin = (Znth i coins_l 0)) \<longrightarrow>
      (1 <= coin) \<longrightarrow>
      (coin <= amount) \<longrightarrow>
      (coin <= j) \<longrightarrow>
      (j <= (amount + 1)) \<longrightarrow>
      (DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>((Znth (j - coin) dp_l 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j <= amount)\<rceil>\<^sub>p &&
  \<lceil>(coinsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(amount <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < coinsSize)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) coins_l)\<rceil>\<^sub>p &&
  \<lceil>(coin = (Znth i coins_l 0))\<rceil>\<^sub>p &&
  \<lceil>(1 <= coin)\<rceil>\<^sub>p &&
  \<lceil>(coin <= amount)\<rceil>\<^sub>p &&
  \<lceil>(coin <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (amount + 1))\<rceil>\<^sub>p &&
  \<lceil>(DpCoinInnerProgress (sublist (0::int) i coins_l :: (int list)) coin dp_l j amount)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''dp'') j (0::int) (amount + 1) dp_l)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))))))"

abbreviation coinChange_partial_solve_wit_6 :: "bool" where
  "coinChange_partial_solve_wit_6 \<equiv>
    (\<forall> (coins_l::(int list)) (coins::int) (coinsSize::int) (amount::int) (dp_l::(int list)) (res::int).
      ((res > 0) \<longrightarrow>
      (0 <= res) \<longrightarrow>
      (res <= amount) \<longrightarrow>
      (DpReachableTable coins_l dp_l (amount + 1)) \<longrightarrow>
      (NoReachableAbove coins_l amount res) \<longrightarrow>
      ((  (IntArray.full coins coinsSize coins_l)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) dp_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))) |-- (  \<lceil>(res > 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= res)\<rceil>\<^sub>p &&
  \<lceil>(res <= amount)\<rceil>\<^sub>p &&
  \<lceil>(DpReachableTable coins_l dp_l (amount + 1))\<rceil>\<^sub>p &&
  \<lceil>(NoReachableAbove coins_l amount res)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (res * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth res dp_l 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''dp'') res (0::int) (amount + 1) dp_l)
  ** (IntArray.full coins coinsSize coins_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (amount + 1) (100001::int))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "MaxReachableAmount", "INT_MIN", "NoReachableAbove", "DpReachableTable", "replace_Znth", "sublist", "DpCoinInnerProgress", "IntArray.seg", "DpPrefixZeroed", "IntArray.undef_seg", "IntArray.full", "IntArray.undef_full", "INT_MAX", "(>=)", "(<=)", "List.list_all"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + coin_change_goal_Operations 
+
  assumes proof_of_coinChange_safety_wit_1: "coinChange_safety_wit_1"
  and proof_of_coinChange_safety_wit_2: "coinChange_safety_wit_2"
  and proof_of_coinChange_safety_wit_3: "coinChange_safety_wit_3"
  and proof_of_coinChange_safety_wit_4: "coinChange_safety_wit_4"
  and proof_of_coinChange_safety_wit_5: "coinChange_safety_wit_5"
  and proof_of_coinChange_safety_wit_6: "coinChange_safety_wit_6"
  and proof_of_coinChange_safety_wit_7: "coinChange_safety_wit_7"
  and proof_of_coinChange_safety_wit_8: "coinChange_safety_wit_8"
  and proof_of_coinChange_safety_wit_9: "coinChange_safety_wit_9"
  and proof_of_coinChange_safety_wit_10: "coinChange_safety_wit_10"
  and proof_of_coinChange_safety_wit_11: "coinChange_safety_wit_11"
  and proof_of_coinChange_safety_wit_12: "coinChange_safety_wit_12"
  and proof_of_coinChange_safety_wit_13: "coinChange_safety_wit_13"
  and proof_of_coinChange_safety_wit_14: "coinChange_safety_wit_14"
  and proof_of_coinChange_safety_wit_15: "coinChange_safety_wit_15"
  and proof_of_coinChange_safety_wit_16: "coinChange_safety_wit_16"
  and proof_of_coinChange_safety_wit_17: "coinChange_safety_wit_17"
  and proof_of_coinChange_safety_wit_18: "coinChange_safety_wit_18"
  and proof_of_coinChange_safety_wit_19: "coinChange_safety_wit_19"
  and proof_of_coinChange_safety_wit_20: "coinChange_safety_wit_20"
  and proof_of_coinChange_safety_wit_21: "coinChange_safety_wit_21"
  and proof_of_coinChange_safety_wit_22: "coinChange_safety_wit_22"
  and proof_of_coinChange_entail_wit_1: "coinChange_entail_wit_1"
  and proof_of_coinChange_entail_wit_2: "coinChange_entail_wit_2"
  and proof_of_coinChange_entail_wit_3: "coinChange_entail_wit_3"
  and proof_of_coinChange_entail_wit_4: "coinChange_entail_wit_4"
  and proof_of_coinChange_entail_wit_5_1: "coinChange_entail_wit_5_1"
  and proof_of_coinChange_entail_wit_5_2: "coinChange_entail_wit_5_2"
  and proof_of_coinChange_entail_wit_6_1: "coinChange_entail_wit_6_1"
  and proof_of_coinChange_entail_wit_6_2: "coinChange_entail_wit_6_2"
  and proof_of_coinChange_entail_wit_7: "coinChange_entail_wit_7"
  and proof_of_coinChange_entail_wit_8: "coinChange_entail_wit_8"
  and proof_of_coinChange_entail_wit_9_1: "coinChange_entail_wit_9_1"
  and proof_of_coinChange_entail_wit_9_2: "coinChange_entail_wit_9_2"
  and proof_of_coinChange_return_wit_1: "coinChange_return_wit_1"
  and proof_of_coinChange_partial_solve_wit_1: "coinChange_partial_solve_wit_1"
  and proof_of_coinChange_partial_solve_wit_2: "coinChange_partial_solve_wit_2"
  and proof_of_coinChange_partial_solve_wit_3: "coinChange_partial_solve_wit_3"
  and proof_of_coinChange_partial_solve_wit_4: "coinChange_partial_solve_wit_4"
  and proof_of_coinChange_partial_solve_wit_5: "coinChange_partial_solve_wit_5"
  and proof_of_coinChange_partial_solve_wit_6: "coinChange_partial_solve_wit_6"

end
