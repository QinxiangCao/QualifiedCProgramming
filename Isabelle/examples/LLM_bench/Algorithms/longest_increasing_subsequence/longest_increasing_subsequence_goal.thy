theory longest_increasing_subsequence_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "longest_increasing_subsequence_lib"
begin

named_theorems longest_increasing_subsequence_goal_vc_proofs "Primary VC proofs"

locale longest_increasing_subsequence_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

local_setup \<open>Printer_External_Syntax.bind [("Forall", "List.list_all")]\<close>

abbreviation lengthOfLIS_safety_wit_1 :: "bool" where
  "lengthOfLIS_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (&(''ans'') # INT |->_)
  ** (IntArray.undef_full &(''dp'') (100000::int))
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (IntArray.full nums numsSize l)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_safety_wit_2 :: "bool" where
  "lengthOfLIS_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''ans'') # INT |-> 1)
  ** (IntArray.undef_full &(''dp'') (100000::int))
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (IntArray.full nums numsSize l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_safety_wit_3 :: "bool" where
  "lengthOfLIS_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d i) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((  (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) i d)
  ** (IntArray.undef_seg &(''dp'') i (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_safety_wit_4 :: "bool" where
  "lengthOfLIS_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d i) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((  (&(''j'') # INT |->_)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) (d @ ((1::int) # ([] :: int list))))
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.full nums numsSize l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_safety_wit_5 :: "bool" where
  "lengthOfLIS_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (&(''candidate'') # INT |->_)
  ** (IntArray.full nums numsSize l)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(((Znth (j - 0) d 0) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth (j - 0) d 0) + 1))\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_safety_wit_6 :: "bool" where
  "lengthOfLIS_safety_wit_6 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (&(''candidate'') # INT |->_)
  ** (IntArray.full nums numsSize l)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_safety_wit_7 :: "bool" where
  "lengthOfLIS_safety_wit_7 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + 1) > (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.full &(''dp'') (i + 1) (replace_Znth i ((Znth (j - 0) d 0) + 1) d :: (int list)))
  ** (IntArray.full nums numsSize l)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_safety_wit_8 :: "bool" where
  "lengthOfLIS_safety_wit_8 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + 1) > (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.full &(''dp'') (i + 1) (replace_Znth i ((Znth (j - 0) d 0) + 1) d :: (int list)))
  ** (IntArray.full nums numsSize l)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_safety_wit_9 :: "bool" where
  "lengthOfLIS_safety_wit_9 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + 1) <= (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_safety_wit_10 :: "bool" where
  "lengthOfLIS_safety_wit_10 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + 1) <= (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_safety_wit_11 :: "bool" where
  "lengthOfLIS_safety_wit_11 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) >= (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_safety_wit_12 :: "bool" where
  "lengthOfLIS_safety_wit_12 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) >= (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_safety_wit_13 :: "bool" where
  "lengthOfLIS_safety_wit_13 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) > ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d (i + 1)) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> (Znth (i - 0) d 0))
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_safety_wit_14 :: "bool" where
  "lengthOfLIS_safety_wit_14 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) > ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d (i + 1)) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> (Znth (i - 0) d 0))
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_safety_wit_15 :: "bool" where
  "lengthOfLIS_safety_wit_15 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) <= ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d (i + 1)) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_safety_wit_16 :: "bool" where
  "lengthOfLIS_safety_wit_16 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) <= ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d (i + 1)) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''ans'') # INT |-> ans)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_entail_wit_1 :: "bool" where
  "lengthOfLIS_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  (IntArray.undef_full &(''dp'') (100000::int))
  ** (IntArray.full nums numsSize l)) |-- (  EX d::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = 0)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISDPTablePrefix l d (0::int))\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l (0::int) (1::int))\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (0::int) d)
  ** (IntArray.undef_seg &(''dp'') (0::int) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(LISBestSoFar l (0::int) (1::int))\<rceil>\<^sub>p &&
  \<lceil>(LISDPTablePrefix l ([] :: int list) (0::int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id463::int. (((0 <= k_id463) & (k_id463 < 0)) \<longrightarrow> ((1 <= (Znth k_id463 ([] :: int list) 0)) & ((Znth k_id463 ([] :: int list) 0) <= (k_id463 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength ([] :: int list)) = 0)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation lengthOfLIS_entail_wit_1_split_goal_1 :: "bool" where
  "lengthOfLIS_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (LISBestSoFar l (0::int) (1::int))))"

abbreviation lengthOfLIS_entail_wit_1_split_goal_2 :: "bool" where
  "lengthOfLIS_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (LISDPTablePrefix l ([] :: int list) (0::int))))"

abbreviation lengthOfLIS_entail_wit_1_split_goal_3 :: "bool" where
  "lengthOfLIS_entail_wit_1_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((1 <= (Znth k ([] :: int list) 0)) & ((Znth k ([] :: int list) 0) <= (k + 1)))))))"

abbreviation lengthOfLIS_entail_wit_1_split_goal_4 :: "bool" where
  "lengthOfLIS_entail_wit_1_split_goal_4 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (Forall ((<=) (-(10000::int)) :: (int => bool)) l) \<longrightarrow>
      (Forall ((>=) (10000::int) :: (int => bool)) l) \<longrightarrow>
      ((Zlength ([] :: int list)) = 0)))"

abbreviation lengthOfLIS_entail_wit_2 :: "bool" where
  "lengthOfLIS_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d i) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) (d @ ((1::int) # ([] :: int list))))
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))
  ** (IntArray.full nums numsSize l)) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id466::int. (((0 <= k_id466) & (k_id466 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id466 d_2 0)) & ((Znth k_id466 d_2 0) <= (k_id466 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISInnerProgress l d_2 i (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k_id467::int. (((0 <= k_id467) & (k_id467 < i)) \<longrightarrow> ((1 <= (Znth k_id467 d 0)) & ((Znth k_id467 d 0) <= (k_id467 + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d i) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(LISInnerProgress l (d @ ((1::int) # ([] :: int list))) i (0::int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id468::int. (((0 <= k_id468) & (k_id468 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id468 (d @ ((1::int) # ([] :: int list))) 0)) & ((Znth k_id468 (d @ ((1::int) # ([] :: int list))) 0) <= (k_id468 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (d @ ((1::int) # ([] :: int list)))) = (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation lengthOfLIS_entail_wit_2_split_goal_1 :: "bool" where
  "lengthOfLIS_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d i) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      (LISInnerProgress l (d @ ((1::int) # ([] :: int list))) i (0::int))))"

abbreviation lengthOfLIS_entail_wit_2_split_goal_2 :: "bool" where
  "lengthOfLIS_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d i) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      (\<forall> k_id471::int. (((0 <= k_id471) & (k_id471 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id471 (d @ ((1::int) # ([] :: int list))) 0)) & ((Znth k_id471 (d @ ((1::int) # ([] :: int list))) 0) <= (k_id471 + 1)))))))"

abbreviation lengthOfLIS_entail_wit_2_split_goal_3 :: "bool" where
  "lengthOfLIS_entail_wit_2_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d i) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength (d @ ((1::int) # ([] :: int list)))) = (i + 1))))"

abbreviation lengthOfLIS_entail_wit_3_1 :: "bool" where
  "lengthOfLIS_entail_wit_3_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + 1) > (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.full &(''dp'') (i + 1) (replace_Znth i ((Znth (j - 0) d 0) + 1) d :: (int list)))
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id474::int. (((0 <= k_id474) & (k_id474 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id474 d_2 0)) & ((Znth k_id474 d_2 0) <= (k_id474 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISInnerProgress l d_2 i (j + 1))\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + 1) > (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k_id475::int. (((0 <= k_id475) & (k_id475 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id475 d 0)) & ((Znth k_id475 d 0) <= (k_id475 + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.full &(''dp'') (i + 1) (replace_Znth i ((Znth (j - 0) d 0) + 1) d :: (int list)))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id476::int. (((0 <= k_id476) & (k_id476 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id476 d_2 0)) & ((Znth k_id476 d_2 0) <= (k_id476 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISInnerProgress l d_2 i (j + 1))\<rceil>\<^sub>p
  &&  (IntArray.seg &(''dp'') (0::int) (i + 1) d_2))))))"

abbreviation lengthOfLIS_entail_wit_3_2 :: "bool" where
  "lengthOfLIS_entail_wit_3_2 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + 1) <= (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id478::int. (((0 <= k_id478) & (k_id478 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id478 d_2 0)) & ((Znth k_id478 d_2 0) <= (k_id478 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISInnerProgress l d_2 i (j + 1))\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + 1) <= (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k_id479::int. (((0 <= k_id479) & (k_id479 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id479 d 0)) & ((Znth k_id479 d 0) <= (k_id479 + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(LISInnerProgress l d i (j + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation lengthOfLIS_entail_wit_3_2_split_goal_1 :: "bool" where
  "lengthOfLIS_entail_wit_3_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + 1) <= (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      (LISInnerProgress l d i (j + 1))))"

abbreviation lengthOfLIS_entail_wit_3_3 :: "bool" where
  "lengthOfLIS_entail_wit_3_3 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) >= (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id482::int. (((0 <= k_id482) & (k_id482 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id482 d_2 0)) & ((Znth k_id482 d_2 0) <= (k_id482 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISInnerProgress l d_2 i (j + 1))\<rceil>\<^sub>p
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
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k_id483::int. (((0 <= k_id483) & (k_id483 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id483 d 0)) & ((Znth k_id483 d 0) <= (k_id483 + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(LISInnerProgress l d i (j + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation lengthOfLIS_entail_wit_3_3_split_goal_1 :: "bool" where
  "lengthOfLIS_entail_wit_3_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) >= (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      (LISInnerProgress l d i (j + 1))))"

abbreviation lengthOfLIS_entail_wit_4 :: "bool" where
  "lengthOfLIS_entail_wit_4 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((j >= i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id486::int. (((0 <= k_id486) & (k_id486 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id486 d_2 0)) & ((Znth k_id486 d_2 0) <= (k_id486 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISDPTablePrefix l d_2 (i + 1))\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((j >= i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k_id487::int. (((0 <= k_id487) & (k_id487 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id487 d 0)) & ((Znth k_id487 d 0) <= (k_id487 + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(LISDPTablePrefix l d (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation lengthOfLIS_entail_wit_4_split_goal_1 :: "bool" where
  "lengthOfLIS_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((j >= i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      (LISDPTablePrefix l d (i + 1))))"

abbreviation lengthOfLIS_entail_wit_5_1 :: "bool" where
  "lengthOfLIS_entail_wit_5_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) > ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d (i + 1)) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Znth (i - 0) d 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 0) d 0) <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id490::int. (((0 <= k_id490) & (k_id490 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id490 d_2 0)) & ((Znth k_id490 d_2 0) <= (k_id490 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISDPTablePrefix l d_2 (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l (i + 1) (Znth (i - 0) d 0))\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) > ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k_id491::int. (((0 <= k_id491) & (k_id491 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id491 d 0)) & ((Znth k_id491 d 0) <= (k_id491 + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d (i + 1)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(LISBestSoFar l (i + 1) (Znth (i - 0) d 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation lengthOfLIS_entail_wit_5_1_split_goal_1 :: "bool" where
  "lengthOfLIS_entail_wit_5_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) > ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d (i + 1)) \<longrightarrow>
      (LISBestSoFar l (i + 1) (Znth (i - 0) d 0))))"

abbreviation lengthOfLIS_entail_wit_5_2 :: "bool" where
  "lengthOfLIS_entail_wit_5_2 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) <= ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d (i + 1)) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  EX d_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id494::int. (((0 <= k_id494) & (k_id494 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id494 d_2 0)) & ((Znth k_id494 d_2 0) <= (k_id494 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISDPTablePrefix l d_2 (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l (i + 1) ans)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d_2)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) <= ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k_id495::int. (((0 <= k_id495) & (k_id495 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id495 d 0)) & ((Znth k_id495 d 0) <= (k_id495 + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d (i + 1)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(LISBestSoFar l (i + 1) ans)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation lengthOfLIS_entail_wit_5_2_split_goal_1 :: "bool" where
  "lengthOfLIS_entail_wit_5_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) <= ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d (i + 1)) \<longrightarrow>
      (LISBestSoFar l (i + 1) ans)))"

abbreviation lengthOfLIS_entail_wit_6 :: "bool" where
  "lengthOfLIS_entail_wit_6 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d i) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) i d)
  ** (IntArray.undef_seg &(''dp'') i (100000::int))) |-- (  \<lceil>(LISLength l ans)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)
  ** (IntArray.undef_full &(''dp'') (100000::int))))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k_id498::int. (((0 <= k_id498) & (k_id498 < i)) \<longrightarrow> ((1 <= (Znth k_id498 d 0)) & ((Znth k_id498 d 0) <= (k_id498 + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d i) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) i d)
  ** (IntArray.undef_seg &(''dp'') i (100000::int))) |-- (  \<lceil>(LISLength l ans)\<rceil>\<^sub>p
  &&  (IntArray.undef_full &(''dp'') (100000::int)))))))"

abbreviation lengthOfLIS_entail_wit_6_split_goal_1 :: "bool" where
  "lengthOfLIS_entail_wit_6_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d i) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) i d)
  ** (IntArray.undef_seg &(''dp'') i (100000::int))) |-- (  \<lceil>(LISLength l ans)\<rceil>\<^sub>p))))"

abbreviation lengthOfLIS_entail_wit_6_split_goal_spatial :: "bool" where
  "lengthOfLIS_entail_wit_6_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d i) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) i d)
  ** (IntArray.undef_seg &(''dp'') i (100000::int))) |-- (  (IntArray.undef_full &(''dp'') (100000::int))))))"

abbreviation lengthOfLIS_return_wit_1 :: "bool" where
  "lengthOfLIS_return_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (ans::int).
      ((LISLength l ans) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)) |-- (  \<lceil>(LISLength l ans)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l)))))"

abbreviation lengthOfLIS_partial_solve_wit_1 :: "bool" where
  "lengthOfLIS_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      ((Zlength d) = i) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d i) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) i d)
  ** (IntArray.undef_seg &(''dp'') i (100000::int))) |-- (  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = i)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id502::int. (((0 <= k_id502) & (k_id502 < i)) \<longrightarrow> ((1 <= (Znth k_id502 d 0)) & ((Znth k_id502 d 0) <= (k_id502 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISDPTablePrefix l d i)\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l i ans)\<rceil>\<^sub>p
  &&  ((&(''dp'') + (i * sizeof(INT))) # INT |->_)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))
  ** (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) i d)))))"

abbreviation lengthOfLIS_partial_solve_wit_2 :: "bool" where
  "lengthOfLIS_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(j < i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id504::int. (((0 <= k_id504) & (k_id504 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id504 d 0)) & ((Znth k_id504 d 0) <= (k_id504 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISInnerProgress l d i j)\<rceil>\<^sub>p
  &&  ((nums + (j * sizeof(INT))) # INT |-> (Znth j l 0))
  ** (IntArray.missing_i nums j (0::int) numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))"

abbreviation lengthOfLIS_partial_solve_wit_3 :: "bool" where
  "lengthOfLIS_partial_solve_wit_3 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(j < i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id506::int. (((0 <= k_id506) & (k_id506 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id506 d 0)) & ((Znth k_id506 d 0) <= (k_id506 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISInnerProgress l d i j)\<rceil>\<^sub>p
  &&  ((nums + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i nums i (0::int) numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))"

abbreviation lengthOfLIS_partial_solve_wit_4 :: "bool" where
  "lengthOfLIS_partial_solve_wit_4 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((Znth j l 0) < (Znth i l 0))\<rceil>\<^sub>p &&
  \<lceil>(j < i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id508::int. (((0 <= k_id508) & (k_id508 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id508 d 0)) & ((Znth k_id508 d 0) <= (k_id508 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISInnerProgress l d i j)\<rceil>\<^sub>p
  &&  ((&(''dp'') + (j * sizeof(INT))) # INT |-> (Znth (j - 0) d 0))
  ** (IntArray.missing_i &(''dp'') j (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))"

abbreviation lengthOfLIS_partial_solve_wit_5 :: "bool" where
  "lengthOfLIS_partial_solve_wit_5 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      (((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((Znth j l 0) < (Znth i l 0))\<rceil>\<^sub>p &&
  \<lceil>(j < i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id510::int. (((0 <= k_id510) & (k_id510 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id510 d 0)) & ((Znth k_id510 d 0) <= (k_id510 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISInnerProgress l d i j)\<rceil>\<^sub>p
  &&  ((&(''dp'') + (i * sizeof(INT))) # INT |-> (Znth (i - 0) d 0))
  ** (IntArray.missing_i &(''dp'') i (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))"

abbreviation lengthOfLIS_partial_solve_wit_6 :: "bool" where
  "lengthOfLIS_partial_solve_wit_6 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (j::int) (ans::int).
      ((((Znth (j - 0) d 0) + 1) > (Znth (i - 0) d 0)) \<longrightarrow>
      ((Znth j l 0) < (Znth i l 0)) \<longrightarrow>
      (j < i) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISInnerProgress l d i j) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(((Znth (j - 0) d 0) + 1) > (Znth (i - 0) d 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth j l 0) < (Znth i l 0))\<rceil>\<^sub>p &&
  \<lceil>(j < i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= i)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id512::int. (((0 <= k_id512) & (k_id512 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id512 d 0)) & ((Znth k_id512 d 0) <= (k_id512 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISInnerProgress l d i j)\<rceil>\<^sub>p
  &&  ((&(''dp'') + (i * sizeof(INT))) # INT |->_)
  ** (IntArray.missing_i &(''dp'') i (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))"

abbreviation lengthOfLIS_partial_solve_wit_7 :: "bool" where
  "lengthOfLIS_partial_solve_wit_7 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d (i + 1)) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id514::int. (((0 <= k_id514) & (k_id514 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id514 d 0)) & ((Znth k_id514 d 0) <= (k_id514 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISDPTablePrefix l d (i + 1))\<rceil>\<^sub>p
  &&  ((&(''dp'') + (i * sizeof(INT))) # INT |-> (Znth (i - 0) d 0))
  ** (IntArray.missing_i &(''dp'') i (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))"

abbreviation lengthOfLIS_partial_solve_wit_8 :: "bool" where
  "lengthOfLIS_partial_solve_wit_8 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (d::(int list)) (i::int) (ans::int).
      (((Znth (i - 0) d 0) > ans) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 100000) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= ans) \<longrightarrow>
      (ans <= numsSize) \<longrightarrow>
      (LISBestSoFar l i ans) \<longrightarrow>
      ((Zlength d) = (i + 1)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (i + 1))) \<longrightarrow> ((1 <= (Znth k d 0)) & ((Znth k d 0) <= (k + 1))))) \<longrightarrow>
      (LISDPTablePrefix l d (i + 1)) \<longrightarrow>
      ((  (IntArray.seg &(''dp'') (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))) |-- (  \<lceil>((Znth (i - 0) d 0) > ans)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = numsSize)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= ans)\<rceil>\<^sub>p &&
  \<lceil>(ans <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(LISBestSoFar l i ans)\<rceil>\<^sub>p &&
  \<lceil>((Zlength d) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id516::int. (((0 <= k_id516) & (k_id516 < (i + 1))) \<longrightarrow> ((1 <= (Znth k_id516 d 0)) & ((Znth k_id516 d 0) <= (k_id516 + 1)))))\<rceil>\<^sub>p &&
  \<lceil>(LISDPTablePrefix l d (i + 1))\<rceil>\<^sub>p
  &&  ((&(''dp'') + (i * sizeof(INT))) # INT |-> (Znth (i - 0) d 0))
  ** (IntArray.missing_i &(''dp'') i (0::int) (i + 1) d)
  ** (IntArray.full nums numsSize l)
  ** (IntArray.undef_seg &(''dp'') (i + 1) (100000::int))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "LISLength", "replace_Znth", "LISInnerProgress", "IntArray.undef_seg", "IntArray.seg", "LISBestSoFar", "LISDPTablePrefix", "IntArray.full", "IntArray.undef_full", "(>=)", "(<=)", "List.list_all", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + longest_increasing_subsequence_goal_Operations 
+
  assumes proof_of_lengthOfLIS_safety_wit_1: "lengthOfLIS_safety_wit_1"
  and proof_of_lengthOfLIS_safety_wit_2: "lengthOfLIS_safety_wit_2"
  and proof_of_lengthOfLIS_safety_wit_3: "lengthOfLIS_safety_wit_3"
  and proof_of_lengthOfLIS_safety_wit_4: "lengthOfLIS_safety_wit_4"
  and proof_of_lengthOfLIS_safety_wit_5: "lengthOfLIS_safety_wit_5"
  and proof_of_lengthOfLIS_safety_wit_6: "lengthOfLIS_safety_wit_6"
  and proof_of_lengthOfLIS_safety_wit_7: "lengthOfLIS_safety_wit_7"
  and proof_of_lengthOfLIS_safety_wit_8: "lengthOfLIS_safety_wit_8"
  and proof_of_lengthOfLIS_safety_wit_9: "lengthOfLIS_safety_wit_9"
  and proof_of_lengthOfLIS_safety_wit_10: "lengthOfLIS_safety_wit_10"
  and proof_of_lengthOfLIS_safety_wit_11: "lengthOfLIS_safety_wit_11"
  and proof_of_lengthOfLIS_safety_wit_12: "lengthOfLIS_safety_wit_12"
  and proof_of_lengthOfLIS_safety_wit_13: "lengthOfLIS_safety_wit_13"
  and proof_of_lengthOfLIS_safety_wit_14: "lengthOfLIS_safety_wit_14"
  and proof_of_lengthOfLIS_safety_wit_15: "lengthOfLIS_safety_wit_15"
  and proof_of_lengthOfLIS_safety_wit_16: "lengthOfLIS_safety_wit_16"
  and proof_of_lengthOfLIS_entail_wit_1: "lengthOfLIS_entail_wit_1"
  and proof_of_lengthOfLIS_entail_wit_2: "lengthOfLIS_entail_wit_2"
  and proof_of_lengthOfLIS_entail_wit_3_1: "lengthOfLIS_entail_wit_3_1"
  and proof_of_lengthOfLIS_entail_wit_3_2: "lengthOfLIS_entail_wit_3_2"
  and proof_of_lengthOfLIS_entail_wit_3_3: "lengthOfLIS_entail_wit_3_3"
  and proof_of_lengthOfLIS_entail_wit_4: "lengthOfLIS_entail_wit_4"
  and proof_of_lengthOfLIS_entail_wit_5_1: "lengthOfLIS_entail_wit_5_1"
  and proof_of_lengthOfLIS_entail_wit_5_2: "lengthOfLIS_entail_wit_5_2"
  and proof_of_lengthOfLIS_entail_wit_6: "lengthOfLIS_entail_wit_6"
  and proof_of_lengthOfLIS_return_wit_1: "lengthOfLIS_return_wit_1"
  and proof_of_lengthOfLIS_partial_solve_wit_1: "lengthOfLIS_partial_solve_wit_1"
  and proof_of_lengthOfLIS_partial_solve_wit_2: "lengthOfLIS_partial_solve_wit_2"
  and proof_of_lengthOfLIS_partial_solve_wit_3: "lengthOfLIS_partial_solve_wit_3"
  and proof_of_lengthOfLIS_partial_solve_wit_4: "lengthOfLIS_partial_solve_wit_4"
  and proof_of_lengthOfLIS_partial_solve_wit_5: "lengthOfLIS_partial_solve_wit_5"
  and proof_of_lengthOfLIS_partial_solve_wit_6: "lengthOfLIS_partial_solve_wit_6"
  and proof_of_lengthOfLIS_partial_solve_wit_7: "lengthOfLIS_partial_solve_wit_7"
  and proof_of_lengthOfLIS_partial_solve_wit_8: "lengthOfLIS_partial_solve_wit_8"

end
