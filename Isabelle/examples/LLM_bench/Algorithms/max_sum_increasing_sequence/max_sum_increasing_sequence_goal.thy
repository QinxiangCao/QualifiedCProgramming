theory max_sum_increasing_sequence_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "max_sum_increasing_sequence_lib"
begin

named_theorems max_sum_increasing_sequence_goal_vc_proofs "Primary VC proofs"

locale max_sum_increasing_sequence_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

abbreviation maxSumIncreasingSequence_safety_wit_1 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100000::int))
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** (IntArray.full nums numsSize l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_2 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100000::int))
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** (IntArray.full nums numsSize l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_3 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''ans'') # INT |->_)
  ** (((cenv_variable_address qcp_selected_env ''dp'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 0 l 0))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (1::int) (100000::int))
  ** (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_4 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> (Znth 0 l 0))
  ** (((cenv_variable_address qcp_selected_env ''dp'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 0 l 0))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (1::int) (100000::int))
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_5 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d i) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) (d @ ((Znth i l 0) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))
  ** (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> ans)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_6 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_6 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> ans)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(((Znth (j - 0) d 0) + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth (j - 0) d 0) + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k_id507::int. (((0 <= k_id507) & (k_id507 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id507 d 0)) & ((Znth k_id507 d 0) <= ((k_id507 + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> ans)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(((Znth (j - 0) d 0) + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth (j - 0) d 0) + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation maxSumIncreasingSequence_safety_wit_6_split_goal_1 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_6_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> ans)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(((Znth (j - 0) d 0) + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_6_split_goal_2 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_6_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** ((cenv_variable_address qcp_selected_env ''candidate'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> ans)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((INT_MIN) <= ((Znth (j - 0) d 0) + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_7 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_7 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + (Znth i l 0)) > (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (replace_Znth i ((Znth (j - 0) d 0) + (Znth i l 0)) d :: (int list)))
  ** (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> ans)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_8 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_8 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + (Znth i l 0)) > (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (replace_Znth i ((Znth (j - 0) d 0) + (Znth i l 0)) d :: (int list)))
  ** (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> ans)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_9 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_9 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + (Znth i l 0)) <= (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> ans)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_10 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_10 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + (Znth i l 0)) <= (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> ans)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_11 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_11 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) >= (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> ans)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_12 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_12 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) >= (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> ans)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_13 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_13 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) > ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d (i + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> (Znth (i - 0) d 0))
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_14 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_14 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) > ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d (i + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> (Znth (i - 0) d 0))
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_15 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_15 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) <= ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d (i + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> ans)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_16 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_16 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) <= ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d (i + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ans'') # INT |-> ans)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_entail_wit_1 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (((cenv_variable_address qcp_selected_env ''dp'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 0 l 0))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (1::int) (100000::int))) |-- (  EX d::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth 0 l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 l 0) <= (1 * 10000))\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = 1)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 1)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d (1::int))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l (1::int) (Znth 0 l 0))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (1::int) d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (1::int) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int).
      (((Znth 0 l 0) <= INT_MAX) \<longrightarrow>
      ((Znth 0 l 0) >= INT_MIN) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (((cenv_variable_address qcp_selected_env ''dp'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 0 l 0))) |-- (  EX d::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth 0 l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 l 0) <= (1 * 10000))\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = 1)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id521::int. (((0 <= k_id521) & (k_id521 < 1)) \<longrightarrow> ((1 <= (Znth k_id521 d 0)) & ((Znth k_id521 d 0) <= ((k_id521 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d (1::int))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l (1::int) (Znth 0 l 0))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (1::int) d))))))"

abbreviation maxSumIncreasingSequence_entail_wit_2 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d i) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) (d @ ((Znth i l 0) # ([] :: int list))))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))
  ** (IntArray.full nums numsSize l)) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id523::int. (((0 <= k_id523) & (k_id523 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id523 d_2 0)) & ((Znth k_id523 d_2 0) <= ((k_id523 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d_2 i (0::int))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k_id524::int. (((0 <= k_id524) & (k_id524 < i)) \<longrightarrow> ((1 <= (Znth k_id524 d 0)) & ((Znth k_id524 d 0) <= ((k_id524 + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d i) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MSISInnerProgress l (d @ ((Znth i l 0) # ([] :: int list))) i (0::int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id525::int. (((0 <= k_id525) & (k_id525 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id525 (d @ ((Znth i l 0) # ([] :: int list))) 0)) & ((Znth k_id525 (d @ ((Znth i l 0) # ([] :: int list))) 0) <= ((k_id525 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (d @ ((Znth i l 0) # ([] :: int list)))) = (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation maxSumIncreasingSequence_entail_wit_2_split_goal_1 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d i) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (MSISInnerProgress l (d @ ((Znth i l 0) # ([] :: int list))) i (0::int))))"

abbreviation maxSumIncreasingSequence_entail_wit_2_split_goal_2 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d i) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (\<forall> k_id528::int. (((0 <= k_id528) & (k_id528 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id528 (d @ ((Znth i l 0) # ([] :: int list))) 0)) & ((Znth k_id528 (d @ ((Znth i l 0) # ([] :: int list))) 0) <= ((k_id528 + 1) * 10000)))))))"

abbreviation maxSumIncreasingSequence_entail_wit_2_split_goal_3 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_2_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d i) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((Zlength (d @ ((Znth i l 0) # ([] :: int list)))) = (i + 1))))"

abbreviation maxSumIncreasingSequence_entail_wit_3_1 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_3_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + (Znth i l 0)) > (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (replace_Znth i ((Znth (j - 0) d 0) + (Znth i l 0)) d :: (int list)))
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id531::int. (((0 <= k_id531) & (k_id531 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id531 d_2 0)) & ((Znth k_id531 d_2 0) <= ((k_id531 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d_2 i (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + (Znth i l 0)) > (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k_id532::int. (((0 <= k_id532) & (k_id532 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id532 d 0)) & ((Znth k_id532 d 0) <= ((k_id532 + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (replace_Znth i ((Znth (j - 0) d 0) + (Znth i l 0)) d :: (int list)))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id533::int. (((0 <= k_id533) & (k_id533 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id533 d_2 0)) & ((Znth k_id533 d_2 0) <= ((k_id533 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d_2 i (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d_2))))))"

abbreviation maxSumIncreasingSequence_entail_wit_3_2 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_3_2 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + (Znth i l 0)) <= (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id535::int. (((0 <= k_id535) & (k_id535 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id535 d_2 0)) & ((Znth k_id535 d_2 0) <= ((k_id535 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d_2 i (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + (Znth i l 0)) <= (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k_id536::int. (((0 <= k_id536) & (k_id536 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id536 d 0)) & ((Znth k_id536 d 0) <= ((k_id536 + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MSISInnerProgress l d i (j + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation maxSumIncreasingSequence_entail_wit_3_2_split_goal_1 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_3_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + (Znth i l 0)) <= (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (MSISInnerProgress l d i (j + 1))))"

abbreviation maxSumIncreasingSequence_entail_wit_3_3 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_3_3 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) >= (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id539::int. (((0 <= k_id539) & (k_id539 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id539 d_2 0)) & ((Znth k_id539 d_2 0) <= ((k_id539 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d_2 i (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) >= (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k_id540::int. (((0 <= k_id540) & (k_id540 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id540 d 0)) & ((Znth k_id540 d 0) <= ((k_id540 + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MSISInnerProgress l d i (j + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation maxSumIncreasingSequence_entail_wit_3_3_split_goal_1 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_3_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) >= (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (MSISInnerProgress l d i (j + 1))))"

abbreviation maxSumIncreasingSequence_entail_wit_4 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_4 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((j >= i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id543::int. (((0 <= k_id543) & (k_id543 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id543 d_2 0)) & ((Znth k_id543 d_2 0) <= ((k_id543 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d_2 (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((j >= i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k_id544::int. (((0 <= k_id544) & (k_id544 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id544 d 0)) & ((Znth k_id544 d 0) <= ((k_id544 + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MSISDPTablePrefix l d (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation maxSumIncreasingSequence_entail_wit_4_split_goal_1 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((j >= i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (MSISDPTablePrefix l d (i + 1))))"

abbreviation maxSumIncreasingSequence_entail_wit_5_1 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_5_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) > ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d (i + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (i - 0) d 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 0) d 0) <= ((i + 1) * 10000))\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id547::int. (((0 <= k_id547) & (k_id547 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id547 d_2 0)) & ((Znth k_id547 d_2 0) <= ((k_id547 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d_2 (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l (i + 1) (Znth (i - 0) d 0))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) > ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k_id548::int. (((0 <= k_id548) & (k_id548 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id548 d 0)) & ((Znth k_id548 d 0) <= ((k_id548 + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d (i + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MSISBestSoFar l (i + 1) (Znth (i - 0) d 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation maxSumIncreasingSequence_entail_wit_5_1_split_goal_1 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_5_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) > ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d (i + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (MSISBestSoFar l (i + 1) (Znth (i - 0) d 0))))"

abbreviation maxSumIncreasingSequence_entail_wit_5_2 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_5_2 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) <= ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d (i + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= ((i + 1) * 10000))\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id551::int. (((0 <= k_id551) & (k_id551 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id551 d_2 0)) & ((Znth k_id551 d_2 0) <= ((k_id551 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d_2 (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l (i + 1) ans)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) <= ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k_id552::int. (((0 <= k_id552) & (k_id552 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id552 d 0)) & ((Znth k_id552 d 0) <= ((k_id552 + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d (i + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MSISBestSoFar l (i + 1) ans)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation maxSumIncreasingSequence_entail_wit_5_2_split_goal_1 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_5_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) <= ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d (i + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (MSISBestSoFar l (i + 1) ans)))"

abbreviation maxSumIncreasingSequence_entail_wit_6 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_6 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d i) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) i d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') i (100000::int))) |-- (  \<lceil>(MSISMaximum l ans)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k_id555::int. (((0 <= k_id555) & (k_id555 < i)) \<longrightarrow> ((1 <= (Znth k_id555 d 0)) & ((Znth k_id555 d 0) <= ((k_id555 + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d i) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) i d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') i (100000::int))) |-- (  \<lceil>(MSISMaximum l ans)\<rceil>\<^sub>p
  &&  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100000::int)))))))"

abbreviation maxSumIncreasingSequence_entail_wit_6_split_goal_1 :: "bool" where
  "maxSumIncreasingSequence_entail_wit_6_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d i) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) i d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') i (100000::int))) |-- (  \<lceil>(MSISMaximum l ans)\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_entail_wit_6_split_goal_spatial :: "bool" where
  "maxSumIncreasingSequence_entail_wit_6_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d i) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) i d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') i (100000::int))) |-- (  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100000::int))))))"

abbreviation maxSumIncreasingSequence_return_wit_1 :: "bool" where
  "maxSumIncreasingSequence_return_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (ans::int).
      ((MSISMaximum l ans) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)) |-- (  \<lceil>(MSISMaximum l ans)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)))))"

abbreviation maxSumIncreasingSequence_partial_solve_wit_1 :: "bool" where
  "maxSumIncreasingSequence_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100000::int))
  ** (IntArray.full nums numsSize l)) |-- (  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((nums + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 0 l 0))
  ** (IntArray.missing_i nums (0::int) (0::int) numsSize l)
  ** (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100000::int))))))"

abbreviation maxSumIncreasingSequence_partial_solve_wit_2 :: "bool" where
  "maxSumIncreasingSequence_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.undef_full (cenv_variable_address qcp_selected_env ''dp'') (100000::int))) |-- (  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (1::int) (100000::int))
  ** (IntArray.full nums numsSize l)))))"

abbreviation maxSumIncreasingSequence_partial_solve_wit_3 :: "bool" where
  "maxSumIncreasingSequence_partial_solve_wit_3 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (((cenv_variable_address qcp_selected_env ''dp'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 0 l 0))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (1::int) (100000::int))
  ** (IntArray.full nums numsSize l)) |-- (  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((nums + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 0 l 0))
  ** (IntArray.missing_i nums (0::int) (0::int) numsSize l)
  ** (((cenv_variable_address qcp_selected_env ''dp'') + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 0 l 0))
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (1::int) (100000::int))))))"

abbreviation maxSumIncreasingSequence_partial_solve_wit_4 :: "bool" where
  "maxSumIncreasingSequence_partial_solve_wit_4 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d i) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) i d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') i (100000::int))) |-- (  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = i)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id559::int. (((0 <= k_id559) & (k_id559 < i)) \<longrightarrow> ((1 <= (Znth k_id559 d 0)) & ((Znth k_id559 d 0) <= ((k_id559 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d i)\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((nums + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i nums i (0::int) numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) i d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') i (100000::int))))))"

abbreviation maxSumIncreasingSequence_partial_solve_wit_5 :: "bool" where
  "maxSumIncreasingSequence_partial_solve_wit_5 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d i) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) i d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') i (100000::int))) |-- (  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = i)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id561::int. (((0 <= k_id561) & (k_id561 < i)) \<longrightarrow> ((1 <= (Znth k_id561 d 0)) & ((Znth k_id561 d 0) <= ((k_id561 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d i)\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))
  ** (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) i d)))))"

abbreviation maxSumIncreasingSequence_partial_solve_wit_6 :: "bool" where
  "maxSumIncreasingSequence_partial_solve_wit_6 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(j < i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id563::int. (((0 <= k_id563) & (k_id563 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id563 d 0)) & ((Znth k_id563 d 0) <= ((k_id563 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d i j)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((nums + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j l 0))
  ** (IntArray.missing_i nums j (0::int) numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))))))"

abbreviation maxSumIncreasingSequence_partial_solve_wit_7 :: "bool" where
  "maxSumIncreasingSequence_partial_solve_wit_7 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(j < i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id565::int. (((0 <= k_id565) & (k_id565 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id565 d 0)) & ((Znth k_id565 d 0) <= ((k_id565 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d i j)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((nums + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i nums i (0::int) numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))))))"

abbreviation maxSumIncreasingSequence_partial_solve_wit_8 :: "bool" where
  "maxSumIncreasingSequence_partial_solve_wit_8 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((Znth j l 0) < (Znth i l 0))\<rceil>\<^sub>p &&
  \<lceil>(j < i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id567::int. (((0 <= k_id567) & (k_id567 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id567 d 0)) & ((Znth k_id567 d 0) <= ((k_id567 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d i j)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (j - 0) d 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''dp'') j (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))))))"

abbreviation maxSumIncreasingSequence_partial_solve_wit_9 :: "bool" where
  "maxSumIncreasingSequence_partial_solve_wit_9 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((Znth j l 0) < (Znth i l 0))\<rceil>\<^sub>p &&
  \<lceil>(j < i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id569::int. (((0 <= k_id569) & (k_id569 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id569 d 0)) & ((Znth k_id569 d 0) <= ((k_id569 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d i j)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((nums + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i nums i (0::int) numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))))))"

abbreviation maxSumIncreasingSequence_partial_solve_wit_10 :: "bool" where
  "maxSumIncreasingSequence_partial_solve_wit_10 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((Znth j l 0) < (Znth i l 0))\<rceil>\<^sub>p &&
  \<lceil>(j < i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id571::int. (((0 <= k_id571) & (k_id571 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id571 d 0)) & ((Znth k_id571 d 0) <= ((k_id571 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d i j)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (i - 0) d 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''dp'') i (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))))))"

abbreviation maxSumIncreasingSequence_partial_solve_wit_11 :: "bool" where
  "maxSumIncreasingSequence_partial_solve_wit_11 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + (Znth i l 0)) > (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(((Znth (j - 0) d 0) + (Znth i l 0)) > (Znth (i - 0) d 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth j l 0) < (Znth i l 0))\<rceil>\<^sub>p &&
  \<lceil>(j < i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id573::int. (((0 <= k_id573) & (k_id573 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id573 d 0)) & ((Znth k_id573 d 0) <= ((k_id573 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d i j)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''dp'') i (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))))))"

abbreviation maxSumIncreasingSequence_partial_solve_wit_12 :: "bool" where
  "maxSumIncreasingSequence_partial_solve_wit_12 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d (i + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id575::int. (((0 <= k_id575) & (k_id575 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id575 d 0)) & ((Znth k_id575 d 0) <= ((k_id575 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (i - 0) d 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''dp'') i (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))))))"

abbreviation maxSumIncreasingSequence_partial_solve_wit_13 :: "bool" where
  "maxSumIncreasingSequence_partial_solve_wit_13 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) > ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= (i * 10000)) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= ((k + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d (i + 1)) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg (cenv_variable_address qcp_selected_env ''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((Znth (i - 0) d 0) > ans)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id577::int. (((0 <= k_id577) & (k_id577 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id577 d 0)) & ((Znth k_id577 d 0) <= ((k_id577 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''dp'') + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (i - 0) d 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''dp'') i (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg (cenv_variable_address qcp_selected_env ''dp'') (i + 1) (100000::int))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "MSISMaximum", "INT_MIN", "INT_MAX", "replace_Znth", "MSISInnerProgress", "IntArray.seg", "MSISBestSoFar", "MSISDPTablePrefix", "IntArray.undef_seg", "IntArray.full", "IntArray.undef_full", "(>=)", "(<=)", "List.list_all", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + max_sum_increasing_sequence_goal_Operations 
+
  assumes proof_of_maxSumIncreasingSequence_safety_wit_1: "maxSumIncreasingSequence_safety_wit_1"
  and proof_of_maxSumIncreasingSequence_safety_wit_2: "maxSumIncreasingSequence_safety_wit_2"
  and proof_of_maxSumIncreasingSequence_safety_wit_3: "maxSumIncreasingSequence_safety_wit_3"
  and proof_of_maxSumIncreasingSequence_safety_wit_4: "maxSumIncreasingSequence_safety_wit_4"
  and proof_of_maxSumIncreasingSequence_safety_wit_5: "maxSumIncreasingSequence_safety_wit_5"
  and proof_of_maxSumIncreasingSequence_safety_wit_6: "maxSumIncreasingSequence_safety_wit_6"
  and proof_of_maxSumIncreasingSequence_safety_wit_7: "maxSumIncreasingSequence_safety_wit_7"
  and proof_of_maxSumIncreasingSequence_safety_wit_8: "maxSumIncreasingSequence_safety_wit_8"
  and proof_of_maxSumIncreasingSequence_safety_wit_9: "maxSumIncreasingSequence_safety_wit_9"
  and proof_of_maxSumIncreasingSequence_safety_wit_10: "maxSumIncreasingSequence_safety_wit_10"
  and proof_of_maxSumIncreasingSequence_safety_wit_11: "maxSumIncreasingSequence_safety_wit_11"
  and proof_of_maxSumIncreasingSequence_safety_wit_12: "maxSumIncreasingSequence_safety_wit_12"
  and proof_of_maxSumIncreasingSequence_safety_wit_13: "maxSumIncreasingSequence_safety_wit_13"
  and proof_of_maxSumIncreasingSequence_safety_wit_14: "maxSumIncreasingSequence_safety_wit_14"
  and proof_of_maxSumIncreasingSequence_safety_wit_15: "maxSumIncreasingSequence_safety_wit_15"
  and proof_of_maxSumIncreasingSequence_safety_wit_16: "maxSumIncreasingSequence_safety_wit_16"
  and proof_of_maxSumIncreasingSequence_entail_wit_1: "maxSumIncreasingSequence_entail_wit_1"
  and proof_of_maxSumIncreasingSequence_entail_wit_2: "maxSumIncreasingSequence_entail_wit_2"
  and proof_of_maxSumIncreasingSequence_entail_wit_3_1: "maxSumIncreasingSequence_entail_wit_3_1"
  and proof_of_maxSumIncreasingSequence_entail_wit_3_2: "maxSumIncreasingSequence_entail_wit_3_2"
  and proof_of_maxSumIncreasingSequence_entail_wit_3_3: "maxSumIncreasingSequence_entail_wit_3_3"
  and proof_of_maxSumIncreasingSequence_entail_wit_4: "maxSumIncreasingSequence_entail_wit_4"
  and proof_of_maxSumIncreasingSequence_entail_wit_5_1: "maxSumIncreasingSequence_entail_wit_5_1"
  and proof_of_maxSumIncreasingSequence_entail_wit_5_2: "maxSumIncreasingSequence_entail_wit_5_2"
  and proof_of_maxSumIncreasingSequence_entail_wit_6: "maxSumIncreasingSequence_entail_wit_6"
  and proof_of_maxSumIncreasingSequence_return_wit_1: "maxSumIncreasingSequence_return_wit_1"
  and proof_of_maxSumIncreasingSequence_partial_solve_wit_1: "maxSumIncreasingSequence_partial_solve_wit_1"
  and proof_of_maxSumIncreasingSequence_partial_solve_wit_2: "maxSumIncreasingSequence_partial_solve_wit_2"
  and proof_of_maxSumIncreasingSequence_partial_solve_wit_3: "maxSumIncreasingSequence_partial_solve_wit_3"
  and proof_of_maxSumIncreasingSequence_partial_solve_wit_4: "maxSumIncreasingSequence_partial_solve_wit_4"
  and proof_of_maxSumIncreasingSequence_partial_solve_wit_5: "maxSumIncreasingSequence_partial_solve_wit_5"
  and proof_of_maxSumIncreasingSequence_partial_solve_wit_6: "maxSumIncreasingSequence_partial_solve_wit_6"
  and proof_of_maxSumIncreasingSequence_partial_solve_wit_7: "maxSumIncreasingSequence_partial_solve_wit_7"
  and proof_of_maxSumIncreasingSequence_partial_solve_wit_8: "maxSumIncreasingSequence_partial_solve_wit_8"
  and proof_of_maxSumIncreasingSequence_partial_solve_wit_9: "maxSumIncreasingSequence_partial_solve_wit_9"
  and proof_of_maxSumIncreasingSequence_partial_solve_wit_10: "maxSumIncreasingSequence_partial_solve_wit_10"
  and proof_of_maxSumIncreasingSequence_partial_solve_wit_11: "maxSumIncreasingSequence_partial_solve_wit_11"
  and proof_of_maxSumIncreasingSequence_partial_solve_wit_12: "maxSumIncreasingSequence_partial_solve_wit_12"
  and proof_of_maxSumIncreasingSequence_partial_solve_wit_13: "maxSumIncreasingSequence_partial_solve_wit_13"

end
