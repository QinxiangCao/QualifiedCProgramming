theory rod_cutting_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "rod_cutting_lib"
begin

named_theorems rod_cutting_goal_vc_proofs "Primary VC proofs"

locale rod_cutting_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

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
      ((  (&(''j'') # INT |->_)
  ** (IntArray.undef_full &(''revenue'') (1001::int))
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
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
      ((  (&(''j'') # INT |->_)
  ** (IntArray.undef_full &(''revenue'') (1001::int))
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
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
      ((  ((&(''revenue'') + (0 * sizeof(INT))) # INT |-> 0)
  ** (IntArray.undef_seg &(''revenue'') (1::int) (1001::int))
  ** (&(''j'') # INT |->_)
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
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
      ((  (&(''best'') # INT |->_)
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
  ** (&(''j'') # INT |-> j)
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (&(''i'') # INT |->_)
  ** (&(''best'') # INT |-> 0)
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
  ** (&(''j'') # INT |-> j)
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (&(''candidate'') # INT |->_)
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
  ** (&(''j'') # INT |-> j)
  ** (&(''i'') # INT |-> i)
  ** (&(''best'') # INT |-> best)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>(((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> k_id436::int. (((0 <= k_id436) & (k_id436 < j)) \<longrightarrow> ((0 <= (Znth k_id436 revenue_l 0)) & ((Znth k_id436 revenue_l 0) <= (k_id436 * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (&(''candidate'') # INT |->_)
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
  ** (&(''j'') # INT |-> j)
  ** (&(''i'') # INT |-> i)
  ** (&(''best'') # INT |-> best)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>(((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (&(''candidate'') # INT |->_)
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
  ** (&(''j'') # INT |-> j)
  ** (&(''i'') # INT |-> i)
  ** (&(''best'') # INT |-> best)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>(((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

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
      ((  (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (&(''candidate'') # INT |->_)
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
  ** (&(''j'') # INT |-> j)
  ** (&(''i'') # INT |-> i)
  ** (&(''best'') # INT |-> best)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>((INT_MIN) <= ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)))\<rceil>\<^sub>p))))"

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
  ** (&(''candidate'') # INT |->_)
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
  ** (&(''j'') # INT |-> j)
  ** (&(''i'') # INT |-> i)
  ** (&(''best'') # INT |-> best)
  ** (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>((j - i) <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
  ** (&(''j'') # INT |-> j)
  ** (&(''i'') # INT |-> i)
  ** (&(''best'') # INT |-> ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)))
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
  ** (&(''j'') # INT |-> j)
  ** (&(''i'') # INT |-> i)
  ** (&(''best'') # INT |-> ((Znth i price_l 0) + (Znth ((j - i) - 0) revenue_l 0)))
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
  ** (&(''j'') # INT |-> j)
  ** (&(''i'') # INT |-> i)
  ** (&(''best'') # INT |-> best)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
  ** (&(''j'') # INT |-> j)
  ** (&(''i'') # INT |-> i)
  ** (&(''best'') # INT |-> best)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.seg &(''revenue'') (0::int) (j + 1) (revenue_l @ (best # ([] :: int list))))
  ** (IntArray.undef_seg &(''revenue'') (j + 1) (1001::int))
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
  ** (&(''j'') # INT |-> j)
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
      ((  (IntArray.seg &(''revenue'') (0::int) (j + 1) (revenue_l @ (best # ([] :: int list))))
  ** (IntArray.undef_seg &(''revenue'') (j + 1) (1001::int))
  ** (&(''price'') # PTR |-> price)
  ** (&(''n'') # INT |-> n)
  ** (&(''j'') # INT |-> j)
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
      ((  ((&(''revenue'') + (0 * sizeof(INT))) # INT |-> 0)
  ** (IntArray.undef_seg &(''revenue'') (1::int) (1001::int))
  ** (IntArray.full price (n + 1) price_l)) |-- (  EX revenue_l::(int list).
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(RodCutRevenueTable price_l revenue_l (1::int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 1)) \<longrightarrow> ((0 <= (Znth k revenue_l 0)) & ((Znth k revenue_l 0) <= (k * 1000000)))))\<rceil>\<^sub>p
  &&  (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg &(''revenue'') (0::int) (1::int) revenue_l)
  ** (IntArray.undef_seg &(''revenue'') (1::int) (1001::int))))))) \<or>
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
      ((  ((&(''revenue'') + (0 * sizeof(INT))) # INT |-> 0)) |-- (  EX revenue_l::(int list).
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(RodCutRevenueTable price_l revenue_l (1::int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id447::int. (((0 <= k_id447) & (k_id447 < 1)) \<longrightarrow> ((0 <= (Znth k_id447 revenue_l 0)) & ((Znth k_id447 revenue_l 0) <= (k_id447 * 1000000)))))\<rceil>\<^sub>p
  &&  (IntArray.seg &(''revenue'') (0::int) (1::int) revenue_l))))))"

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
  ** (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  EX revenue_l_2::(int list).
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
  \<lceil>(\<forall> k_id449::int. (((0 <= k_id449) & (k_id449 < j)) \<longrightarrow> ((0 <= (Znth k_id449 revenue_l_2 0)) & ((Znth k_id449 revenue_l_2 0) <= (k_id449 * 1000000)))))\<rceil>\<^sub>p
  &&  (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg &(''revenue'') (0::int) j revenue_l_2)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))))))) \<or>
(
(\<forall> (price_l::(int list)) (n::int) (revenue_l::(int list)) (j::int).
      ((j <= n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (n + 1)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (\<forall> k_id450::int. (((0 <= k_id450) & (k_id450 < j)) \<longrightarrow> ((0 <= (Znth k_id450 revenue_l 0)) & ((Znth k_id450 revenue_l 0) <= (k_id450 * 1000000))))) \<longrightarrow>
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
      ((  (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  EX revenue_l_2::(int list).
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
  \<lceil>(\<forall> k_id453::int. (((0 <= k_id453) & (k_id453 < j)) \<longrightarrow> ((0 <= (Znth k_id453 revenue_l_2 0)) & ((Znth k_id453 revenue_l_2 0) <= (k_id453 * 1000000)))))\<rceil>\<^sub>p
  &&  (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg &(''revenue'') (0::int) j revenue_l_2)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))))))) \<or>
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
      (\<forall> k_id454::int. (((0 <= k_id454) & (k_id454 < j)) \<longrightarrow> ((0 <= (Znth k_id454 revenue_l 0)) & ((Znth k_id454 revenue_l 0) <= (k_id454 * 1000000))))) \<longrightarrow>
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
      ((  (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  EX revenue_l_2::(int list).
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
  \<lceil>(\<forall> k_id458::int. (((0 <= k_id458) & (k_id458 < j)) \<longrightarrow> ((0 <= (Znth k_id458 revenue_l_2 0)) & ((Znth k_id458 revenue_l_2 0) <= (k_id458 * 1000000)))))\<rceil>\<^sub>p
  &&  (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg &(''revenue'') (0::int) j revenue_l_2)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))))))) \<or>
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
      (\<forall> k_id459::int. (((0 <= k_id459) & (k_id459 < j)) \<longrightarrow> ((0 <= (Znth k_id459 revenue_l 0)) & ((Znth k_id459 revenue_l 0) <= (k_id459 * 1000000))))) \<longrightarrow>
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
      ((  (IntArray.seg &(''revenue'') (0::int) (j + 1) (revenue_l @ (best # ([] :: int list))))
  ** (IntArray.undef_seg &(''revenue'') (j + 1) (1001::int))
  ** (IntArray.full price (n + 1) price_l)) |-- (  EX revenue_l_2::(int list).
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(RodCutRevenueTable price_l revenue_l_2 (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id462::int. (((0 <= k_id462) & (k_id462 < (j + 1))) \<longrightarrow> ((0 <= (Znth k_id462 revenue_l_2 0)) & ((Znth k_id462 revenue_l_2 0) <= (k_id462 * 1000000)))))\<rceil>\<^sub>p
  &&  (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg &(''revenue'') (0::int) (j + 1) revenue_l_2)
  ** (IntArray.undef_seg &(''revenue'') (j + 1) (1001::int))))))) \<or>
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
      (\<forall> k_id463::int. (((0 <= k_id463) & (k_id463 < j)) \<longrightarrow> ((0 <= (Znth k_id463 revenue_l 0)) & ((Znth k_id463 revenue_l 0) <= (k_id463 * 1000000))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id464::int. (((0 <= k_id464) & (k_id464 < (j + 1))) \<longrightarrow> ((0 <= (Znth k_id464 (revenue_l @ (best # ([] :: int list))) 0)) & ((Znth k_id464 (revenue_l @ (best # ([] :: int list))) 0) <= (k_id464 * 1000000)))))\<rceil>\<^sub>p &&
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
      (\<forall> k_id466::int. (((0 <= k_id466) & (k_id466 < (j + 1))) \<longrightarrow> ((0 <= (Znth k_id466 (revenue_l @ (best # ([] :: int list))) 0)) & ((Znth k_id466 (revenue_l @ (best # ([] :: int list))) 0) <= (k_id466 * 1000000)))))))"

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
      ((  (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>(j = (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(RodCutOptimalRevenue price_l n (Znth (n - 0) revenue_l 0))\<rceil>\<^sub>p
  &&  (IntArray.full price (n + 1) price_l)
  ** (IntArray.undef_full &(''revenue'') (1001::int))))))) \<or>
(
(\<forall> (price_l::(int list)) (n::int) (revenue_l::(int list)) (j::int).
      ((j > n) \<longrightarrow>
      (n <= 1000) \<longrightarrow>
      (Forall ((<=) (0::int) :: (int => bool)) price_l) \<longrightarrow>
      (Forall ((>=) (1000000::int) :: (int => bool)) price_l) \<longrightarrow>
      (1 <= j) \<longrightarrow>
      (j <= (n + 1)) \<longrightarrow>
      (RodCutRevenueTable price_l revenue_l j) \<longrightarrow>
      (\<forall> k_id469::int. (((0 <= k_id469) & (k_id469 < j)) \<longrightarrow> ((0 <= (Znth k_id469 revenue_l 0)) & ((Znth k_id469 revenue_l 0) <= (k_id469 * 1000000))))) \<longrightarrow>
      ((  (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>(RodCutOptimalRevenue price_l n (Znth (n - 0) revenue_l 0))\<rceil>\<^sub>p
  &&  (IntArray.undef_full &(''revenue'') (1001::int)))))))"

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
      ((  (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>(RodCutOptimalRevenue price_l n (Znth (n - 0) revenue_l 0))\<rceil>\<^sub>p))))"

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
      ((  (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  (IntArray.undef_full &(''revenue'') (1001::int))))))"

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
      ((  (IntArray.undef_full &(''revenue'') (1001::int))
  ** (IntArray.full price (n + 1) price_l)) |-- (  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength price_l) = (n + 1))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 price_l 0) = 0)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p
  &&  ((&(''revenue'') + (0 * sizeof(INT))) # INT |->_)
  ** (IntArray.undef_seg &(''revenue'') (1::int) (1001::int))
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
  ** (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>(i <= j)\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> k_id473::int. (((0 <= k_id473) & (k_id473 < j)) \<longrightarrow> ((0 <= (Znth k_id473 revenue_l 0)) & ((Znth k_id473 revenue_l 0) <= (k_id473 * 1000000)))))\<rceil>\<^sub>p
  &&  ((price + (i * sizeof(INT))) # INT |-> (Znth i price_l 0))
  ** (IntArray.missing_i price i (0::int) (n + 1) price_l)
  ** (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))))))"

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
  ** (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>(i <= j)\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> k_id475::int. (((0 <= k_id475) & (k_id475 < j)) \<longrightarrow> ((0 <= (Znth k_id475 revenue_l 0)) & ((Znth k_id475 revenue_l 0) <= (k_id475 * 1000000)))))\<rceil>\<^sub>p
  &&  ((&(''revenue'') + ((j - i) * sizeof(INT))) # INT |-> (Znth ((j - i) - 0) revenue_l 0))
  ** (IntArray.missing_i &(''revenue'') (j - i) (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))))))"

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
  ** (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>(i > j)\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> k_id477::int. (((0 <= k_id477) & (k_id477 < j)) \<longrightarrow> ((0 <= (Znth k_id477 revenue_l 0)) & ((Znth k_id477 revenue_l 0) <= (k_id477 * 1000000)))))\<rceil>\<^sub>p
  &&  ((&(''revenue'') + (j * sizeof(INT))) # INT |->_)
  ** (IntArray.undef_seg &(''revenue'') (j + 1) (1001::int))
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.seg &(''revenue'') (0::int) j revenue_l)))))"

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
  ** (IntArray.seg &(''revenue'') (0::int) j revenue_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))) |-- (  \<lceil>(j > n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 1000)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (0::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (1000000::int) :: (int => bool)) price_l)\<rceil>\<^sub>p &&
  \<lceil>(1 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(RodCutRevenueTable price_l revenue_l j)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id479::int. (((0 <= k_id479) & (k_id479 < j)) \<longrightarrow> ((0 <= (Znth k_id479 revenue_l 0)) & ((Znth k_id479 revenue_l 0) <= (k_id479 * 1000000)))))\<rceil>\<^sub>p
  &&  ((&(''revenue'') + (n * sizeof(INT))) # INT |-> (Znth (n - 0) revenue_l 0))
  ** (IntArray.missing_i &(''revenue'') n (0::int) j revenue_l)
  ** (IntArray.full price (n + 1) price_l)
  ** (IntArray.undef_seg &(''revenue'') j (1001::int))))))"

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
