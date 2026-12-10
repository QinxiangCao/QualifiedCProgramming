theory max_sum_increasing_sequence_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "max_sum_increasing_sequence_lib"
begin

named_theorems max_sum_increasing_sequence_goal_vc_proofs "Primary VC proofs"

locale max_sum_increasing_sequence_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

abbreviation maxSumIncreasingSequence_safety_wit_1 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.undef_full &(''dp'') (100000::int))
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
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
      ((  (IntArray.undef_full &(''dp'') (100000::int))
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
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
      ((  (&(''ans'') # INT |->_)
  ** ((&(''dp'') + (0 * sizeof(INT))) # INT |-> (Znth 0 l 0))
  ** (IntArray.undef_seg &(''dp'') (1::int) (100000::int))
  ** (IntArray.full nums numsSize l)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation maxSumIncreasingSequence_safety_wit_4 :: "bool" where
  "maxSumIncreasingSequence_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (IntArray.full nums numsSize l)
  ** (&(''ans'') # INT |-> (Znth 0 l 0))
  ** ((&(''dp'') + (0 * sizeof(INT))) # INT |-> (Znth 0 l 0))
  ** (IntArray.undef_seg &(''dp'') (1::int) (100000::int))
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (&(''j'') # INT |->_)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) (d @ ((Znth i l 0) # ([] :: int list))))
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))
  ** (IntArray.full nums numsSize l)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> ans)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (&(''candidate'') # INT |->_)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(((Znth (j - 0) d 0) + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> k_id458::int. (((0 <= k_id458) & (k_id458 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id458 d 0)) & ((Znth k_id458 d 0) <= ((k_id458 + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (&(''candidate'') # INT |->_)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(((Znth (j - 0) d 0) + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (&(''candidate'') # INT |->_)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(((Znth (j - 0) d 0) + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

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
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (&(''candidate'') # INT |->_)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((INT_MIN) <= ((Znth (j - 0) d 0) + (Znth i l 0)))\<rceil>\<^sub>p))))"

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
      ((  (IntArray.full &(''dp'') (i + 1) (replace_Znth i ((Znth (j - 0) d 0) + (Znth i l 0)) d :: (int list)))
  ** (IntArray.full nums numsSize l)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.full &(''dp'') (i + 1) (replace_Znth i ((Znth (j - 0) d 0) + (Znth i l 0)) d :: (int list)))
  ** (IntArray.full nums numsSize l)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> (Znth (i - 0) d 0))
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> (Znth (i - 0) d 0))
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** ((&(''dp'') + (0 * sizeof(INT))) # INT |-> (Znth 0 l 0))
  ** (IntArray.undef_seg &(''dp'') (1::int) (100000::int))) |-- (  EX d::(int list).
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
  ** (IntArray.seg &(''dp'') (0::int) (1::int) d)
  ** (IntArray.undef_seg &(''dp'') (1::int) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int).
      (((Znth 0 l 0) <= INT_MAX) \<longrightarrow>
      ((Znth 0 l 0) >= INT_MIN) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((&(''dp'') + (0 * sizeof(INT))) # INT |-> (Znth 0 l 0))) |-- (  EX d::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth 0 l 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 l 0) <= (1 * 10000))\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = 1)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id472::int. (((0 <= k_id472) & (k_id472 < 1)) \<longrightarrow> ((1 <= (Znth k_id472 d 0)) & ((Znth k_id472 d 0) <= ((k_id472 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d (1::int))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l (1::int) (Znth 0 l 0))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.seg &(''dp'') (0::int) (1::int) d))))))"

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
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) (d @ ((Znth i l 0) # ([] :: int list))))
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))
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
  \<lceil>(\<forall> k_id474::int. (((0 <= k_id474) & (k_id474 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id474 d_2 0)) & ((Znth k_id474 d_2 0) <= ((k_id474 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d_2 i (0::int))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))) \<or>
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
      (\<forall> k_id475::int. (((0 <= k_id475) & (k_id475 < i)) \<longrightarrow> ((1 <= (Znth k_id475 d 0)) & ((Znth k_id475 d 0) <= ((k_id475 + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d i) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MSISInnerProgress l (d @ ((Znth i l 0) # ([] :: int list))) i (0::int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id476::int. (((0 <= k_id476) & (k_id476 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id476 (d @ ((Znth i l 0) # ([] :: int list))) 0)) & ((Znth k_id476 (d @ ((Znth i l 0) # ([] :: int list))) 0) <= ((k_id476 + 1) * 10000)))))\<rceil>\<^sub>p &&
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
      (\<forall> k_id479::int. (((0 <= k_id479) & (k_id479 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id479 (d @ ((Znth i l 0) # ([] :: int list))) 0)) & ((Znth k_id479 (d @ ((Znth i l 0) # ([] :: int list))) 0) <= ((k_id479 + 1) * 10000)))))))"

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
      ((  (IntArray.full &(''dp'') (i + 1) (replace_Znth i ((Znth (j - 0) d 0) + (Znth i l 0)) d :: (int list)))
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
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
  \<lceil>(\<forall> k_id482::int. (((0 <= k_id482) & (k_id482 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id482 d_2 0)) & ((Znth k_id482 d_2 0) <= ((k_id482 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d_2 i (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))) \<or>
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
      (\<forall> k_id483::int. (((0 <= k_id483) & (k_id483 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id483 d 0)) & ((Znth k_id483 d 0) <= ((k_id483 + 1) * 10000))))) \<longrightarrow>
      (MSISInnerProgress l d i j) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full &(''dp'') (i + 1) (replace_Znth i ((Znth (j - 0) d 0) + (Znth i l 0)) d :: (int list)))) |-- (  EX d_2::(int list).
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
  \<lceil>(\<forall> k_id484::int. (((0 <= k_id484) & (k_id484 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id484 d_2 0)) & ((Znth k_id484 d_2 0) <= ((k_id484 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d_2 i (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.seg &(''dp'') (0::int) (i + 1) d_2))))))"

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
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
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
  \<lceil>(\<forall> k_id486::int. (((0 <= k_id486) & (k_id486 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id486 d_2 0)) & ((Znth k_id486 d_2 0) <= ((k_id486 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d_2 i (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))) \<or>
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
      (\<forall> k_id487::int. (((0 <= k_id487) & (k_id487 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id487 d 0)) & ((Znth k_id487 d 0) <= ((k_id487 + 1) * 10000))))) \<longrightarrow>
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
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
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
  \<lceil>(\<forall> k_id490::int. (((0 <= k_id490) & (k_id490 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id490 d_2 0)) & ((Znth k_id490 d_2 0) <= ((k_id490 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d_2 i (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))) \<or>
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
      (\<forall> k_id491::int. (((0 <= k_id491) & (k_id491 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id491 d 0)) & ((Znth k_id491 d 0) <= ((k_id491 + 1) * 10000))))) \<longrightarrow>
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
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id494::int. (((0 <= k_id494) & (k_id494 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id494 d_2 0)) & ((Znth k_id494 d_2 0) <= ((k_id494 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d_2 (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))) \<or>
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
      (\<forall> k_id495::int. (((0 <= k_id495) & (k_id495 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id495 d 0)) & ((Znth k_id495 d 0) <= ((k_id495 + 1) * 10000))))) \<longrightarrow>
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
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (i - 0) d 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 0) d 0) <= ((i + 1) * 10000))\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id498::int. (((0 <= k_id498) & (k_id498 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id498 d_2 0)) & ((Znth k_id498 d_2 0) <= ((k_id498 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d_2 (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l (i + 1) (Znth (i - 0) d 0))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))) \<or>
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
      (\<forall> k_id499::int. (((0 <= k_id499) & (k_id499 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id499 d 0)) & ((Znth k_id499 d 0) <= ((k_id499 + 1) * 10000))))) \<longrightarrow>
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
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= ((i + 1) * 10000))\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id502::int. (((0 <= k_id502) & (k_id502 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id502 d_2 0)) & ((Znth k_id502 d_2 0) <= ((k_id502 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d_2 (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l (i + 1) ans)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))) \<or>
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
      (\<forall> k_id503::int. (((0 <= k_id503) & (k_id503 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id503 d 0)) & ((Znth k_id503 d 0) <= ((k_id503 + 1) * 10000))))) \<longrightarrow>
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
  ** (IntArray.seg &(''dp'') (0::int) i d)
  ** (IntArray.undef_seg &(''dp'') i (100000::int))) |-- (  \<lceil>(MSISMaximum l ans)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.undef_full &(''dp'') (100000::int))))))) \<or>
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
      (\<forall> k_id506::int. (((0 <= k_id506) & (k_id506 < i)) \<longrightarrow> ((1 <= (Znth k_id506 d 0)) & ((Znth k_id506 d 0) <= ((k_id506 + 1) * 10000))))) \<longrightarrow>
      (MSISDPTablePrefix l d i) \<longrightarrow>
      (MSISBestSoFar l i ans) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) i d)
  ** (IntArray.undef_seg &(''dp'') i (100000::int))) |-- (  \<lceil>(MSISMaximum l ans)\<rceil>\<^sub>p
  &&  (IntArray.undef_full &(''dp'') (100000::int)))))))"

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
      ((  (IntArray.seg &(''dp'') (0::int) i d)
  ** (IntArray.undef_seg &(''dp'') i (100000::int))) |-- (  \<lceil>(MSISMaximum l ans)\<rceil>\<^sub>p))))"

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
      ((  (IntArray.seg &(''dp'') (0::int) i d)
  ** (IntArray.undef_seg &(''dp'') i (100000::int))) |-- (  (IntArray.undef_full &(''dp'') (100000::int))))))"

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
      ((  (IntArray.undef_full &(''dp'') (100000::int))
  ** (IntArray.full nums numsSize l)) |-- (  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((nums + (0 * sizeof(INT))) # INT |-> (Znth 0 l 0))
  ** (IntArray.missing_i nums (0::int) (0::int) numsSize l)
  ** (IntArray.undef_full &(''dp'') (100000::int))))))"

abbreviation maxSumIncreasingSequence_partial_solve_wit_2 :: "bool" where
  "maxSumIncreasingSequence_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.undef_full &(''dp'') (100000::int))) |-- (  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((&(''dp'') + (0 * sizeof(INT))) # INT |->_)
  ** (IntArray.undef_seg &(''dp'') (1::int) (100000::int))
  ** (IntArray.full nums numsSize l)))))"

abbreviation maxSumIncreasingSequence_partial_solve_wit_3 :: "bool" where
  "maxSumIncreasingSequence_partial_solve_wit_3 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (1::int) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  ((&(''dp'') + (0 * sizeof(INT))) # INT |-> (Znth 0 l 0))
  ** (IntArray.undef_seg &(''dp'') (1::int) (100000::int))
  ** (IntArray.full nums numsSize l)) |-- (  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((nums + (0 * sizeof(INT))) # INT |-> (Znth 0 l 0))
  ** (IntArray.missing_i nums (0::int) (0::int) numsSize l)
  ** ((&(''dp'') + (0 * sizeof(INT))) # INT |-> (Znth 0 l 0))
  ** (IntArray.undef_seg &(''dp'') (1::int) (100000::int))))))"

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
  ** (IntArray.seg &(''dp'') (0::int) i d)
  ** (IntArray.undef_seg &(''dp'') i (100000::int))) |-- (  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = i)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id510::int. (((0 <= k_id510) & (k_id510 < i)) \<longrightarrow> ((1 <= (Znth k_id510 d 0)) & ((Znth k_id510 d 0) <= ((k_id510 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d i)\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((nums + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i nums i (0::int) numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) i d)
  ** (IntArray.undef_seg &(''dp'') i (100000::int))))))"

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
  ** (IntArray.seg &(''dp'') (0::int) i d)
  ** (IntArray.undef_seg &(''dp'') i (100000::int))) |-- (  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = i)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id512::int. (((0 <= k_id512) & (k_id512 < i)) \<longrightarrow> ((1 <= (Znth k_id512 d 0)) & ((Znth k_id512 d 0) <= ((k_id512 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d i)\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((&(''dp'') + (i * sizeof(INT))) # INT |->_)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))
  ** (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) i d)))))"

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
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(j < i)\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> k_id514::int. (((0 <= k_id514) & (k_id514 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id514 d 0)) & ((Znth k_id514 d 0) <= ((k_id514 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d i j)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((nums + (j * sizeof(INT))) # INT |-> (Znth j l 0))
  ** (IntArray.missing_i nums j (0::int) numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))"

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
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(j < i)\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> k_id516::int. (((0 <= k_id516) & (k_id516 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id516 d 0)) & ((Znth k_id516 d 0) <= ((k_id516 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d i j)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((nums + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i nums i (0::int) numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))"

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
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((Znth j l 0) < (Znth i l 0))\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> k_id518::int. (((0 <= k_id518) & (k_id518 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id518 d 0)) & ((Znth k_id518 d 0) <= ((k_id518 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d i j)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((&(''dp'') + (j * sizeof(INT))) # INT |-> (Znth (j - 0) d 0))
  ** (IntArray.missing_i &(''dp'') j (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))"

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
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((Znth j l 0) < (Znth i l 0))\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> k_id520::int. (((0 <= k_id520) & (k_id520 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id520 d 0)) & ((Znth k_id520 d 0) <= ((k_id520 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d i j)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((nums + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i nums i (0::int) numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))"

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
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((Znth j l 0) < (Znth i l 0))\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> k_id522::int. (((0 <= k_id522) & (k_id522 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id522 d 0)) & ((Znth k_id522 d 0) <= ((k_id522 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d i j)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((&(''dp'') + (i * sizeof(INT))) # INT |-> (Znth (i - 0) d 0))
  ** (IntArray.missing_i &(''dp'') i (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))"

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
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(((Znth (j - 0) d 0) + (Znth i l 0)) > (Znth (i - 0) d 0))\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> k_id524::int. (((0 <= k_id524) & (k_id524 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id524 d 0)) & ((Znth k_id524 d 0) <= ((k_id524 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISInnerProgress l d i j)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((&(''dp'') + (i * sizeof(INT))) # INT |->_)
  ** (IntArray.missing_i &(''dp'') i (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))"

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
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id526::int. (((0 <= k_id526) & (k_id526 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id526 d 0)) & ((Znth k_id526 d 0) <= ((k_id526 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((&(''dp'') + (i * sizeof(INT))) # INT |-> (Znth (i - 0) d 0))
  ** (IntArray.missing_i &(''dp'') i (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))"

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
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((Znth (i - 0) d 0) > ans)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= (i * 10000))\<rceil>\<^sub>p &&
  \<lceil>(MSISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id528::int. (((0 <= k_id528) & (k_id528 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id528 d 0)) & ((Znth k_id528 d 0) <= ((k_id528 + 1) * 10000)))))\<rceil>\<^sub>p &&
  \<lceil>(MSISDPTablePrefix l d (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(Forall ((<=) (1::int) :: (int => bool)) l)\<rceil>\<^sub>p &&
  \<lceil>(Forall ((>=) (10000::int) :: (int => bool)) l)\<rceil>\<^sub>p
  &&  ((&(''dp'') + (i * sizeof(INT))) # INT |-> (Znth (i - 0) d 0))
  ** (IntArray.missing_i &(''dp'') i (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))"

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
