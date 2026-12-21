theory rod_cutting_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "rod_cutting_lib"
begin

named_theorems rod_cutting_goal_vc_proofs "Primary VC proofs"

locale rod_cutting_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

abbreviation rod_cutting_safety_wit_1 :: "bool" where
  "rod_cutting_safety_wit_1 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      ((Zlength price_l) = (n + 1)) \<longrightarrow>
      ((Znth 0 price_l 0) = 0) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** (IntArray.undef_full (cenv_variable_address qcp_selected_env ''revenue'') (1001::int))
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full price (n + 1) price_l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation rod_cutting_safety_wit_2 :: "bool" where
  "rod_cutting_safety_wit_2 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      ((Zlength price_l) = (n + 1)) \<longrightarrow>
      ((Znth 0 price_l 0) = 0) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** (IntArray.undef_full (cenv_variable_address qcp_selected_env ''revenue'') (1001::int))
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full price (n + 1) price_l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation rod_cutting_safety_wit_3 :: "bool" where
  "rod_cutting_safety_wit_3 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      ((Zlength price_l) = (n + 1)) \<longrightarrow>
      ((Znth 0 price_l 0) = 0) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      ((  (((cenv_variable_address qcp_selected_env ''revenue'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> 0)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') (1::int) (1001::int))
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full price (n + 1) price_l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation rod_cutting_safety_wit_4 :: "bool" where
  "rod_cutting_safety_wit_4 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int).
      ((j <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (n + 1)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''best'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation rod_cutting_safety_wit_5 :: "bool" where
  "rod_cutting_safety_wit_5 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int).
      ((j <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (n + 1)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation rod_cutting_safety_wit_6 :: "bool" where
  "rod_cutting_safety_wit_6 \<equiv>
    (
(\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>(((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k_id485::int. (((0 <= k_id485) & (k_id485 < j)) \<longrightarrow> ((0 <= (Znth k_id485 revenue_l 0)) & ((Znth k_id485 revenue_l 0) <= (k_id485 * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>(((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)))\<rceil>\<^sub>p)))))"

abbreviation rod_cutting_safety_wit_6_split_goal_1 :: "bool" where
  "rod_cutting_safety_wit_6_split_goal_1 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>(((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation rod_cutting_safety_wit_6_split_goal_2 :: "bool" where
  "rod_cutting_safety_wit_6_split_goal_2 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>((INT_MIN) <= ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)))\<rceil>\<^sub>p))))"

abbreviation rod_cutting_safety_wit_7 :: "bool" where
  "rod_cutting_safety_wit_7 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.full price (n + 1) price_l)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>((j - i) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j - i))\<rceil>\<^sub>p))))"

abbreviation rod_cutting_safety_wit_8 :: "bool" where
  "rod_cutting_safety_wit_8 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((best < ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0))) \<longrightarrow>
      (i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation rod_cutting_safety_wit_9 :: "bool" where
  "rod_cutting_safety_wit_9 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((best < ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0))) \<longrightarrow>
      (i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation rod_cutting_safety_wit_10 :: "bool" where
  "rod_cutting_safety_wit_10 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((best >= ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0))) \<longrightarrow>
      (i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation rod_cutting_safety_wit_11 :: "bool" where
  "rod_cutting_safety_wit_11 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((best >= ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0))) \<longrightarrow>
      (i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''best'') # INT |-> best)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation rod_cutting_safety_wit_12 :: "bool" where
  "rod_cutting_safety_wit_12 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((i > j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) (j + 1) (revenue_l @ (best # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') (j + 1) (1001::int))
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full price (n + 1) price_l)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation rod_cutting_safety_wit_13 :: "bool" where
  "rod_cutting_safety_wit_13 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((i > j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) (j + 1) (revenue_l @ (best # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') (j + 1) (1001::int))
  ** ((cenv_variable_address qcp_selected_env ''price'') # PTR |-> price)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full price (n + 1) price_l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation rod_cutting_entail_wit_1 :: "bool" where
  "rod_cutting_entail_wit_1 \<equiv>
    (
(\<forall> (price_l::(int list)) (price::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      ((Zlength price_l) = (n + 1)) \<longrightarrow>
      ((Znth 0 price_l 0) = 0) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      ((  (((cenv_variable_address qcp_selected_env ''revenue'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> 0)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') (1::int) (1001::int))
  ** (IntArray.full price (n + 1) price_l)) |-- (  EX revenue_l::(int list).
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(RodCutRevenueTable price_l revenue_l (1::int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 1)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000)))))\<rceil>\<^sub>p
  &&  (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) (1::int) revenue_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') (1::int) (1001::int))))))) \<or>
(
(\<forall> (price_l::(int list)) (n::int).
      ((0 <= INT_MAX) \<longrightarrow>
      (0 >= INT_MIN) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      ((Zlength price_l) = (n + 1)) \<longrightarrow>
      ((Znth 0 price_l 0) = 0) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      ((  (((cenv_variable_address qcp_selected_env ''revenue'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> 0)) |-- (  EX revenue_l::(int list).
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(RodCutRevenueTable price_l revenue_l (1::int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id496::int. (((0 <= k_id496) & (k_id496 < 1)) \<longrightarrow> ((0 <= (Znth k_id496 revenue_l 0)) & ((Znth k_id496 revenue_l 0) <= (k_id496 * 1000000)))))\<rceil>\<^sub>p
  &&  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) (1::int) revenue_l))))))"

abbreviation rod_cutting_entail_wit_2 :: "bool" where
  "rod_cutting_entail_wit_2 \<equiv>
    (
(\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int).
      ((j <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (n + 1)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  EX revenue_l_2::(int list).
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j * 1000000))\<rceil>\<^sub>p &&
  \<lceil>(RodCutRevenueTable price_l revenue_l_2 j)\<rceil>\<^sub>p &&
  \<lceil>(RodCutScanBest price_l revenue_l_2 j (1::int) (0::int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id498::int. (((0 <= k_id498) & (k_id498 < j)) \<longrightarrow> ((0 <= (Znth k_id498 revenue_l_2 0)) & ((Znth k_id498 revenue_l_2 0) <= (k_id498 * 1000000)))))\<rceil>\<^sub>p
  &&  (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))))))) \<or>
(
(\<forall> (price_l::(int list)) (n::int) (revenue_l::(int list)) (j::int).
      ((j <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (n + 1)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (\<forall> k_id499::int. (((0 <= k_id499) & (k_id499 < j)) \<longrightarrow> ((0 <= (Znth k_id499 revenue_l 0)) & ((Znth k_id499 revenue_l 0) <= (k_id499 * 1000000))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(RodCutScanBest price_l revenue_l j (1::int) (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation rod_cutting_entail_wit_2_split_goal_1 :: "bool" where
  "rod_cutting_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (price_l::(int list)) (n::int) (revenue_l::(int list)) (j::int).
      ((j <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (n + 1)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j (1::int) (0::int))))"

abbreviation rod_cutting_entail_wit_3_1 :: "bool" where
  "rod_cutting_entail_wit_3_1 \<equiv>
    (
(\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((best < ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0))) \<longrightarrow>
      (i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  EX revenue_l_2::(int list).
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)))\<rceil>\<^sub>p &&
  \<lceil>(((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)) <= (j * 1000000))\<rceil>\<^sub>p &&
  \<lceil>(RodCutRevenueTable price_l revenue_l_2 j)\<rceil>\<^sub>p &&
  \<lceil>(RodCutScanBest price_l revenue_l_2 j (i + 1) ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id502::int. (((0 <= k_id502) & (k_id502 < j)) \<longrightarrow> ((0 <= (Znth k_id502 revenue_l_2 0)) & ((Znth k_id502 revenue_l_2 0) <= (k_id502 * 1000000)))))\<rceil>\<^sub>p
  &&  (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))))))) \<or>
(
(\<forall> (price_l::(int list)) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((best < ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0))) \<longrightarrow>
      (i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k_id503::int. (((0 <= k_id503) & (k_id503 < j)) \<longrightarrow> ((0 <= (Znth k_id503 revenue_l 0)) & ((Znth k_id503 revenue_l 0) <= (k_id503 * 1000000))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(RodCutScanBest price_l revenue_l j (i + 1) ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)))\<rceil>\<^sub>p &&
  \<lceil>(((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)) <= (j * 1000000))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation rod_cutting_entail_wit_3_1_split_goal_1 :: "bool" where
  "rod_cutting_entail_wit_3_1_split_goal_1 \<equiv>
    (\<forall> (price_l::(int list)) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((best < ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0))) \<longrightarrow>
      (i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j (i + 1) ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)))))"

abbreviation rod_cutting_entail_wit_3_1_split_goal_2 :: "bool" where
  "rod_cutting_entail_wit_3_1_split_goal_2 \<equiv>
    (\<forall> (price_l::(int list)) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((best < ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0))) \<longrightarrow>
      (i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      (((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)) <= (j * 1000000))))"

abbreviation rod_cutting_entail_wit_3_2 :: "bool" where
  "rod_cutting_entail_wit_3_2 \<equiv>
    (
(\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((best >= ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0))) \<longrightarrow>
      (i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  EX revenue_l_2::(int list).
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= best)\<rceil>\<^sub>p &&
  \<lceil>(best <= (j * 1000000))\<rceil>\<^sub>p &&
  \<lceil>(RodCutRevenueTable price_l revenue_l_2 j)\<rceil>\<^sub>p &&
  \<lceil>(RodCutScanBest price_l revenue_l_2 j (i + 1) best)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id507::int. (((0 <= k_id507) & (k_id507 < j)) \<longrightarrow> ((0 <= (Znth k_id507 revenue_l_2 0)) & ((Znth k_id507 revenue_l_2 0) <= (k_id507 * 1000000)))))\<rceil>\<^sub>p
  &&  (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))))))) \<or>
(
(\<forall> (price_l::(int list)) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((best >= ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0))) \<longrightarrow>
      (i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k_id508::int. (((0 <= k_id508) & (k_id508 < j)) \<longrightarrow> ((0 <= (Znth k_id508 revenue_l 0)) & ((Znth k_id508 revenue_l 0) <= (k_id508 * 1000000))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(RodCutScanBest price_l revenue_l j (i + 1) best)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation rod_cutting_entail_wit_3_2_split_goal_1 :: "bool" where
  "rod_cutting_entail_wit_3_2_split_goal_1 \<equiv>
    (\<forall> (price_l::(int list)) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((best >= ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0))) \<longrightarrow>
      (i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j (i + 1) best)))"

abbreviation rod_cutting_entail_wit_4 :: "bool" where
  "rod_cutting_entail_wit_4 \<equiv>
    (
(\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((i > j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) (j + 1) (revenue_l @ (best # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') (j + 1) (1001::int))
  ** (IntArray.full price (n + 1) price_l)) |-- (  EX revenue_l_2::(int list).
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(RodCutRevenueTable price_l revenue_l_2 (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id511::int. (((0 <= k_id511) & (k_id511 < (j + 1))) \<longrightarrow> ((0 <= (Znth k_id511 revenue_l_2 0)) & ((Znth k_id511 revenue_l_2 0) <= (k_id511 * 1000000)))))\<rceil>\<^sub>p
  &&  (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) (j + 1) revenue_l_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') (j + 1) (1001::int))))))) \<or>
(
(\<forall> (price_l::(int list)) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((i > j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k_id512::int. (((0 <= k_id512) & (k_id512 < j)) \<longrightarrow> ((0 <= (Znth k_id512 revenue_l 0)) & ((Znth k_id512 revenue_l 0) <= (k_id512 * 1000000))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id513::int. (((0 <= k_id513) & (k_id513 < (j + 1))) \<longrightarrow> ((0 <= (Znth k_id513 (revenue_l @ (best # ([] :: int list))) 0)) & ((Znth k_id513 (revenue_l @ (best # ([] :: int list))) 0) <= (k_id513 * 1000000)))))\<rceil>\<^sub>p &&
  \<lceil>(RodCutRevenueTable price_l (revenue_l @ (best # ([] :: int list))) (j + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation rod_cutting_entail_wit_4_split_goal_1 :: "bool" where
  "rod_cutting_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (price_l::(int list)) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((i > j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      (\<forall> k_id515::int. (((0 <= k_id515) & (k_id515 < (j + 1))) \<longrightarrow> ((0 <= (Znth k_id515 (revenue_l @ (best # ([] :: int list))) 0)) & ((Znth k_id515 (revenue_l @ (best # ([] :: int list))) 0) <= (k_id515 * 1000000)))))))"

abbreviation rod_cutting_entail_wit_4_split_goal_2 :: "bool" where
  "rod_cutting_entail_wit_4_split_goal_2 \<equiv>
    (\<forall> (price_l::(int list)) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((i > j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      (RodCutRevenueTable price_l (revenue_l @ (best # ([] :: int list))) (j + 1))))"

abbreviation rod_cutting_entail_wit_5 :: "bool" where
  "rod_cutting_entail_wit_5 \<equiv>
    (
(\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int).
      ((j > n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (n + 1)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>(j = (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(RodCutOptimalRevenue price_l n (Znth (n - 0) revenue_l 0))\<rceil>\<^sub>p
  &&  (IntArray.full price (n + 1) price_l)
  ** (IntArray.undef_full (cenv_variable_address qcp_selected_env ''revenue'') (1001::int))))))) \<or>
(
(\<forall> (price_l::(int list)) (n::int) (revenue_l::(int list)) (j::int).
      ((j > n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (n + 1)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (\<forall> k_id518::int. (((0 <= k_id518) & (k_id518 < j)) \<longrightarrow> ((0 <= (Znth k_id518 revenue_l 0)) & ((Znth k_id518 revenue_l 0) <= (k_id518 * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>(RodCutOptimalRevenue price_l n (Znth (n - 0) revenue_l 0))\<rceil>\<^sub>p
  &&  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''revenue'') (1001::int)))))))"

abbreviation rod_cutting_entail_wit_5_split_goal_1 :: "bool" where
  "rod_cutting_entail_wit_5_split_goal_1 \<equiv>
    (\<forall> (price_l::(int list)) (n::int) (revenue_l::(int list)) (j::int).
      ((j > n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (n + 1)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>(RodCutOptimalRevenue price_l n (Znth (n - 0) revenue_l 0))\<rceil>\<^sub>p))))"

abbreviation rod_cutting_entail_wit_5_split_goal_spatial :: "bool" where
  "rod_cutting_entail_wit_5_split_goal_spatial \<equiv>
    (\<forall> (price_l::(int list)) (n::int) (revenue_l::(int list)) (j::int).
      ((j > n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (n + 1)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''revenue'') (1001::int))))))"

abbreviation rod_cutting_return_wit_1 :: "bool" where
  "rod_cutting_return_wit_1 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (j::int) (result::int).
      ((j = (n + 1)) \<longrightarrow>
      (RodCutOptimalRevenue price_l n result) \<longrightarrow>
      ((  (IntArray.full price (n + 1) price_l)) |-- (  \<lceil>(RodCutOptimalRevenue price_l n result)\<rceil>\<^sub>p
  &&  (IntArray.full price (n + 1) price_l)))))"

abbreviation rod_cutting_partial_solve_wit_1 :: "bool" where
  "rod_cutting_partial_solve_wit_1 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      ((Zlength price_l) = (n + 1)) \<longrightarrow>
      ((Znth 0 price_l 0) = 0) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      ((  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''revenue'') (1001::int))
  ** (IntArray.full price (n + 1) price_l)) |-- (  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength price_l) = (n + 1))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 price_l 0) = 0)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''revenue'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') (1::int) (1001::int))
  ** (IntArray.full price (n + 1) price_l)))))"

abbreviation rod_cutting_partial_solve_wit_2 :: "bool" where
  "rod_cutting_partial_solve_wit_2 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>(i <= j)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= best)\<rceil>\<^sub>p &&
  \<lceil>(best <= (j * 1000000))\<rceil>\<^sub>p &&
  \<lceil>(RodCutRevenueTable price_l revenue_l j)\<rceil>\<^sub>p &&
  \<lceil>(RodCutScanBest price_l revenue_l j i best)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id522::int. (((0 <= k_id522) & (k_id522 < j)) \<longrightarrow> ((0 <= (Znth k_id522 revenue_l 0)) & ((Znth k_id522 revenue_l 0) <= (k_id522 * 1000000)))))\<rceil>\<^sub>p
  &&  ((price + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i price_l 0))
  ** (IntArray.missing_i price i (0::int) (n + 1) price_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))))))"

abbreviation rod_cutting_partial_solve_wit_3 :: "bool" where
  "rod_cutting_partial_solve_wit_3 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((i <= j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>(i <= j)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= best)\<rceil>\<^sub>p &&
  \<lceil>(best <= (j * 1000000))\<rceil>\<^sub>p &&
  \<lceil>(RodCutRevenueTable price_l revenue_l j)\<rceil>\<^sub>p &&
  \<lceil>(RodCutScanBest price_l revenue_l j i best)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id524::int. (((0 <= k_id524) & (k_id524 < j)) \<longrightarrow> ((0 <= (Znth k_id524 revenue_l 0)) & ((Znth k_id524 revenue_l 0) <= (k_id524 * 1000000)))))\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''revenue'') + ((j - i) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth ((j - i) - 0) revenue_l 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''revenue'') (j - i) (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))))))"

abbreviation rod_cutting_partial_solve_wit_4 :: "bool" where
  "rod_cutting_partial_solve_wit_4 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int) (i::int) (best::int).
      ((i > j) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= (j + 1)) \<longrightarrow>
      (0 <= best) \<longrightarrow>
      (best <= (j * 1000000)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (RodCutScanBest price_l revenue_l j i best) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>(i > j)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= best)\<rceil>\<^sub>p &&
  \<lceil>(best <= (j * 1000000))\<rceil>\<^sub>p &&
  \<lceil>(RodCutRevenueTable price_l revenue_l j)\<rceil>\<^sub>p &&
  \<lceil>(RodCutScanBest price_l revenue_l j i best)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id526::int. (((0 <= k_id526) & (k_id526 < j)) \<longrightarrow> ((0 <= (Znth k_id526 revenue_l 0)) & ((Znth k_id526 revenue_l 0) <= (k_id526 * 1000000)))))\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''revenue'') + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') (j + 1) (1001::int))
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)))))"

abbreviation rod_cutting_partial_solve_wit_5 :: "bool" where
  "rod_cutting_partial_solve_wit_5 \<equiv>
    (\<forall> (price_l::(int list)) (price::int) (n::int) (revenue_l::(int list)) (j::int).
      ((j > n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (n + 1)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < j)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000))))) \<longrightarrow>
      ((  (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))) |-- (  \<lceil>(j > n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(RodCutRevenueTable price_l revenue_l j)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id528::int. (((0 <= k_id528) & (k_id528 < j)) \<longrightarrow> ((0 <= (Znth k_id528 revenue_l 0)) & ((Znth k_id528 revenue_l 0) <= (k_id528 * 1000000)))))\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''revenue'') + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (n - 0) revenue_l 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''revenue'') n (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''revenue'') j (1001::int))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "RodCutOptimalRevenue", "INT_MIN", "INT_MAX", "RodCutScanBest", "IntArray.seg", "RodCutRevenueTable", "IntArray.undef_seg", "IntArray.full", "IntArray.undef_full", "(>=)", "(<=)", "List.list_all", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + rod_cutting_goal_Operations 
+
  assumes proof_of_rod_cutting_safety_wit_1: "rod_cutting_safety_wit_1"
  and proof_of_rod_cutting_safety_wit_2: "rod_cutting_safety_wit_2"
  and proof_of_rod_cutting_safety_wit_3: "rod_cutting_safety_wit_3"
  and proof_of_rod_cutting_safety_wit_4: "rod_cutting_safety_wit_4"
  and proof_of_rod_cutting_safety_wit_5: "rod_cutting_safety_wit_5"
  and proof_of_rod_cutting_safety_wit_6: "rod_cutting_safety_wit_6"
  and proof_of_rod_cutting_safety_wit_7: "rod_cutting_safety_wit_7"
  and proof_of_rod_cutting_safety_wit_8: "rod_cutting_safety_wit_8"
  and proof_of_rod_cutting_safety_wit_9: "rod_cutting_safety_wit_9"
  and proof_of_rod_cutting_safety_wit_10: "rod_cutting_safety_wit_10"
  and proof_of_rod_cutting_safety_wit_11: "rod_cutting_safety_wit_11"
  and proof_of_rod_cutting_safety_wit_12: "rod_cutting_safety_wit_12"
  and proof_of_rod_cutting_safety_wit_13: "rod_cutting_safety_wit_13"
  and proof_of_rod_cutting_entail_wit_1: "rod_cutting_entail_wit_1"
  and proof_of_rod_cutting_entail_wit_2: "rod_cutting_entail_wit_2"
  and proof_of_rod_cutting_entail_wit_3_1: "rod_cutting_entail_wit_3_1"
  and proof_of_rod_cutting_entail_wit_3_2: "rod_cutting_entail_wit_3_2"
  and proof_of_rod_cutting_entail_wit_4: "rod_cutting_entail_wit_4"
  and proof_of_rod_cutting_entail_wit_5: "rod_cutting_entail_wit_5"
  and proof_of_rod_cutting_return_wit_1: "rod_cutting_return_wit_1"
  and proof_of_rod_cutting_partial_solve_wit_1: "rod_cutting_partial_solve_wit_1"
  and proof_of_rod_cutting_partial_solve_wit_2: "rod_cutting_partial_solve_wit_2"
  and proof_of_rod_cutting_partial_solve_wit_3: "rod_cutting_partial_solve_wit_3"
  and proof_of_rod_cutting_partial_solve_wit_4: "rod_cutting_partial_solve_wit_4"
  and proof_of_rod_cutting_partial_solve_wit_5: "rod_cutting_partial_solve_wit_5"

end
