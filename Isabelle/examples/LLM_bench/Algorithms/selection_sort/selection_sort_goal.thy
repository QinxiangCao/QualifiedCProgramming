theory selection_sort_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "selection_sort_lib"
begin

named_theorems selection_sort_goal_vc_proofs "Primary VC proofs"

locale selection_sort_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation sortArray_safety_wit_1 :: "bool" where
  "sortArray_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (IntArray.full nums numsSize l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_2 :: "bool" where
  "sortArray_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      ((  (&(''j'') # INT |->_)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (IntArray.full nums numsSize a)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_3 :: "bool" where
  "sortArray_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      ((  (&(''j'') # INT |->_)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (IntArray.full nums numsSize a)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_4 :: "bool" where
  "sortArray_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Znth j a 0) < (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  (IntArray.full nums numsSize (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)))
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_5 :: "bool" where
  "sortArray_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Znth j a 0) < (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  (IntArray.full nums numsSize (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)))
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_6 :: "bool" where
  "sortArray_safety_wit_6 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Znth j a 0) >= (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  (IntArray.full nums numsSize a)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_7 :: "bool" where
  "sortArray_safety_wit_7 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Znth j a 0) >= (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  (IntArray.full nums numsSize a)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_8 :: "bool" where
  "sortArray_safety_wit_8 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int) (j::int).
      ((j >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (IntArray.full nums numsSize a)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_9 :: "bool" where
  "sortArray_safety_wit_9 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int) (j::int).
      ((j >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (IntArray.full nums numsSize a)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation sortArray_entail_wit_1 :: "bool" where
  "sortArray_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((  (&(''i'') # INT |-> 0)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (IntArray.full nums numsSize l)) |-- (  EX a::(int list). EX i::int.
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i a :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0)))))\<rceil>\<^sub>p
  &&  (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (IntArray.full nums numsSize a)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int).
      (((Zlength l) = numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> p_id447::int. (\<forall> q_id448::int. (((((0 <= p_id447) & (p_id447 < 0)) & (0 <= q_id448)) & (q_id448 < numsSize)) \<longrightarrow> ((Znth p_id447 l 0) <= (Znth q_id448 l 0)))))\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) (0::int) l :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation sortArray_entail_wit_1_split_goal_1 :: "bool" where
  "sortArray_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int).
      (((Zlength l) = numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < 0)) & (0 <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p l 0) <= (Znth q l 0)))))))"

abbreviation sortArray_entail_wit_1_split_goal_2 :: "bool" where
  "sortArray_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int).
      (((Zlength l) = numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) (0::int) l :: (int list)))))"

abbreviation sortArray_entail_wit_1_split_goal_3 :: "bool" where
  "sortArray_entail_wit_1_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int).
      (((Zlength l) = numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l)))"

abbreviation sortArray_entail_wit_2 :: "bool" where
  "sortArray_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int).
      ((i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      ((  (&(''j'') # INT |-> (i + 1))
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (IntArray.full nums numsSize a)) |-- (  EX a_2::(int list). EX i_2::int. EX j::int.
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>(i_2 < numsSize)\<rceil>\<^sub>p &&
  \<lceil>((i_2 + 1) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i_2 a_2 :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id453::int. (\<forall> q_id454::int. (((((0 <= p_id453) & (p_id453 < i_2)) & (i_2 <= q_id454)) & (q_id454 < numsSize)) \<longrightarrow> ((Znth p_id453 a_2 0) <= (Znth q_id454 a_2 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i_2 j a_2 :: (int list)) (Znth i_2 a_2 0))\<rceil>\<^sub>p
  &&  (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i_2)
  ** (&(''j'') # INT |-> j)
  ** (IntArray.full nums numsSize a_2)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (a::(int list)) (i::int).
      (((Zlength a) = numsSize) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p_id455::int. (\<forall> q_id456::int. (((((0 <= p_id455) & (p_id455 < i)) & (i <= q_id456)) & (q_id456 < numsSize)) \<longrightarrow> ((Znth p_id455 a 0) <= (Znth q_id456 a 0))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(selection_minimum (sublist i (i + 1) a :: (int list)) (Znth i a 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation sortArray_entail_wit_2_split_goal_1 :: "bool" where
  "sortArray_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (a::(int list)) (i::int).
      (((Zlength a) = numsSize) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i (i + 1) a :: (int list)) (Znth i a 0))))"

abbreviation sortArray_entail_wit_3_1 :: "bool" where
  "sortArray_entail_wit_3_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Znth j a 0) < (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  (IntArray.full nums numsSize (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)))
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> (j + 1))) |-- (  EX a_2::(int list). EX i_2::int. EX j_2::int.
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>(i_2 < numsSize)\<rceil>\<^sub>p &&
  \<lceil>((i_2 + 1) <= j_2)\<rceil>\<^sub>p &&
  \<lceil>(j_2 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i_2 a_2 :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id461::int. (\<forall> q_id462::int. (((((0 <= p_id461) & (p_id461 < i_2)) & (i_2 <= q_id462)) & (q_id462 < numsSize)) \<longrightarrow> ((Znth p_id461 a_2 0) <= (Znth q_id462 a_2 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i_2 j_2 a_2 :: (int list)) (Znth i_2 a_2 0))\<rceil>\<^sub>p
  &&  (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i_2)
  ** (&(''j'') # INT |-> j_2)
  ** (IntArray.full nums numsSize a_2)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Zlength (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list))) = numsSize) \<longrightarrow>
      ((Znth j a 0) < (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p_id463::int. (\<forall> q_id464::int. (((((0 <= p_id463) & (p_id463 < i)) & (i <= q_id464)) & (q_id464 < numsSize)) \<longrightarrow> ((Znth p_id463 a 0) <= (Znth q_id464 a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(selection_minimum (sublist i (j + 1) (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) :: (int list)) (Znth i (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) 0))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id465::int. (\<forall> q_id466::int. (((((0 <= p_id465) & (p_id465 < i)) & (i <= q_id466)) & (q_id466 < numsSize)) \<longrightarrow> ((Znth p_id465 (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) 0) <= (Znth q_id466 (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) 0)))))\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation sortArray_entail_wit_3_1_split_goal_1 :: "bool" where
  "sortArray_entail_wit_3_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Zlength (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list))) = numsSize) \<longrightarrow>
      ((Znth j a 0) < (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      (selection_minimum (sublist i (j + 1) (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) :: (int list)) (Znth i (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) 0))))"

abbreviation sortArray_entail_wit_3_1_split_goal_2 :: "bool" where
  "sortArray_entail_wit_3_1_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Zlength (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list))) = numsSize) \<longrightarrow>
      ((Znth j a 0) < (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      (\<forall> p_id471::int. (\<forall> q_id472::int. (((((0 <= p_id471) & (p_id471 < i)) & (i <= q_id472)) & (q_id472 < numsSize)) \<longrightarrow> ((Znth p_id471 (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) 0) <= (Znth q_id472 (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) 0)))))))"

abbreviation sortArray_entail_wit_3_1_split_goal_3 :: "bool" where
  "sortArray_entail_wit_3_1_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Zlength (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list))) = numsSize) \<longrightarrow>
      ((Znth j a 0) < (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) :: (int list)))))"

abbreviation sortArray_entail_wit_3_1_split_goal_4 :: "bool" where
  "sortArray_entail_wit_3_1_split_goal_4 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Zlength (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list))) = numsSize) \<longrightarrow>
      ((Znth j a 0) < (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)))))"

abbreviation sortArray_entail_wit_3_2 :: "bool" where
  "sortArray_entail_wit_3_2 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Znth j a 0) >= (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  (IntArray.full nums numsSize a)
  ** (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> (j + 1))) |-- (  EX a_2::(int list). EX i_2::int. EX j_2::int.
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>(i_2 < numsSize)\<rceil>\<^sub>p &&
  \<lceil>((i_2 + 1) <= j_2)\<rceil>\<^sub>p &&
  \<lceil>(j_2 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i_2 a_2 :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id479::int. (\<forall> q_id480::int. (((((0 <= p_id479) & (p_id479 < i_2)) & (i_2 <= q_id480)) & (q_id480 < numsSize)) \<longrightarrow> ((Znth p_id479 a_2 0) <= (Znth q_id480 a_2 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i_2 j_2 a_2 :: (int list)) (Znth i_2 a_2 0))\<rceil>\<^sub>p
  &&  (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i_2)
  ** (&(''j'') # INT |-> j_2)
  ** (IntArray.full nums numsSize a_2)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Zlength a) = numsSize) \<longrightarrow>
      ((Znth j a 0) >= (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p_id481::int. (\<forall> q_id482::int. (((((0 <= p_id481) & (p_id481 < i)) & (i <= q_id482)) & (q_id482 < numsSize)) \<longrightarrow> ((Znth p_id481 a 0) <= (Znth q_id482 a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(selection_minimum (sublist i (j + 1) a :: (int list)) (Znth i a 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation sortArray_entail_wit_3_2_split_goal_1 :: "bool" where
  "sortArray_entail_wit_3_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Zlength a) = numsSize) \<longrightarrow>
      ((Znth j a 0) >= (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      (selection_minimum (sublist i (j + 1) a :: (int list)) (Znth i a 0))))"

abbreviation sortArray_entail_wit_4 :: "bool" where
  "sortArray_entail_wit_4 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int) (j::int).
      ((j >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> (i + 1))
  ** (IntArray.full nums numsSize a)) |-- (  EX a_2::(int list). EX i_2::int.
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>(i_2 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i_2 a_2 :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id487::int. (\<forall> q_id488::int. (((((0 <= p_id487) & (p_id487 < i_2)) & (i_2 <= q_id488)) & (q_id488 < numsSize)) \<longrightarrow> ((Znth p_id487 a_2 0) <= (Znth q_id488 a_2 0)))))\<rceil>\<^sub>p
  &&  (&(''nums'') # PTR |-> nums)
  ** (&(''numsSize'') # INT |-> numsSize)
  ** (&(''i'') # INT |-> i_2)
  ** (IntArray.full nums numsSize a_2)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Zlength a) = numsSize) \<longrightarrow>
      (j >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p_id489::int. (\<forall> q_id490::int. (((((0 <= p_id489) & (p_id489 < i)) & (i <= q_id490)) & (q_id490 < numsSize)) \<longrightarrow> ((Znth p_id489 a 0) <= (Znth q_id490 a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> p_id491::int. (\<forall> q_id492::int. (((((0 <= p_id491) & (p_id491 < (i + 1))) & ((i + 1) <= q_id492)) & (q_id492 < numsSize)) \<longrightarrow> ((Znth p_id491 a 0) <= (Znth q_id492 a 0)))))\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) (i + 1) a :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation sortArray_entail_wit_4_split_goal_1 :: "bool" where
  "sortArray_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Zlength a) = numsSize) \<longrightarrow>
      (j >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      (\<forall> p_id495::int. (\<forall> q_id496::int. (((((0 <= p_id495) & (p_id495 < (i + 1))) & ((i + 1) <= q_id496)) & (q_id496 < numsSize)) \<longrightarrow> ((Znth p_id495 a 0) <= (Znth q_id496 a 0)))))))"

abbreviation sortArray_entail_wit_4_split_goal_2 :: "bool" where
  "sortArray_entail_wit_4_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Zlength a) = numsSize) \<longrightarrow>
      (j >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) (i + 1) a :: (int list)))))"

abbreviation sortArray_return_wit_1 :: "bool" where
  "sortArray_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int).
      ((i >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      ((  (IntArray.full nums numsSize a)) |-- (  EX l1::(int list).
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l1)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing l1)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l1)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (a::(int list)) (i::int).
      (((Zlength a) = numsSize) \<longrightarrow>
      (i >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p_id501::int. (\<forall> q_id502::int. (((((0 <= p_id501) & (p_id501 < i)) & (i <= q_id502)) & (q_id502 < numsSize)) \<longrightarrow> ((Znth p_id501 a 0) <= (Znth q_id502 a 0))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ListLib.increasing a)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation sortArray_return_wit_1_split_goal_1 :: "bool" where
  "sortArray_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (a::(int list)) (i::int).
      (((Zlength a) = numsSize) \<longrightarrow>
      (i >= numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (ListLib.increasing a)))"

abbreviation sortArray_partial_solve_wit_1 :: "bool" where
  "sortArray_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int) (j::int).
      ((j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  (IntArray.full nums numsSize a)) |-- (  \<lceil>(j < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i a :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id507::int. (\<forall> q_id508::int. (((((0 <= p_id507) & (p_id507 < i)) & (i <= q_id508)) & (q_id508 < numsSize)) \<longrightarrow> ((Znth p_id507 a 0) <= (Znth q_id508 a 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j a :: (int list)) (Znth i a 0))\<rceil>\<^sub>p
  &&  ((nums + (j * sizeof(INT))) # INT |-> (Znth j a 0))
  ** (IntArray.missing_i nums j (0::int) numsSize a)))))"

abbreviation sortArray_partial_solve_wit_2 :: "bool" where
  "sortArray_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int) (j::int).
      ((j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  (IntArray.full nums numsSize a)) |-- (  \<lceil>(j < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i a :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id511::int. (\<forall> q_id512::int. (((((0 <= p_id511) & (p_id511 < i)) & (i <= q_id512)) & (q_id512 < numsSize)) \<longrightarrow> ((Znth p_id511 a 0) <= (Znth q_id512 a 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j a :: (int list)) (Znth i a 0))\<rceil>\<^sub>p
  &&  ((nums + (i * sizeof(INT))) # INT |-> (Znth i a 0))
  ** (IntArray.missing_i nums i (0::int) numsSize a)))))"

abbreviation sortArray_partial_solve_wit_3 :: "bool" where
  "sortArray_partial_solve_wit_3 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Znth j a 0) < (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  (IntArray.full nums numsSize a)) |-- (  \<lceil>((Znth j a 0) < (Znth i a 0))\<rceil>\<^sub>p &&
  \<lceil>(j < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i a :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id515::int. (\<forall> q_id516::int. (((((0 <= p_id515) & (p_id515 < i)) & (i <= q_id516)) & (q_id516 < numsSize)) \<longrightarrow> ((Znth p_id515 a 0) <= (Znth q_id516 a 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j a :: (int list)) (Znth i a 0))\<rceil>\<^sub>p
  &&  ((nums + (i * sizeof(INT))) # INT |-> (Znth i a 0))
  ** (IntArray.missing_i nums i (0::int) numsSize a)))))"

abbreviation sortArray_partial_solve_wit_4 :: "bool" where
  "sortArray_partial_solve_wit_4 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Znth j a 0) < (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  (IntArray.full nums numsSize a)) |-- (  \<lceil>((Znth j a 0) < (Znth i a 0))\<rceil>\<^sub>p &&
  \<lceil>(j < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i a :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id519::int. (\<forall> q_id520::int. (((((0 <= p_id519) & (p_id519 < i)) & (i <= q_id520)) & (q_id520 < numsSize)) \<longrightarrow> ((Znth p_id519 a 0) <= (Znth q_id520 a 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j a :: (int list)) (Znth i a 0))\<rceil>\<^sub>p
  &&  ((nums + (j * sizeof(INT))) # INT |-> (Znth j a 0))
  ** (IntArray.missing_i nums j (0::int) numsSize a)))))"

abbreviation sortArray_partial_solve_wit_5 :: "bool" where
  "sortArray_partial_solve_wit_5 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Znth j a 0) < (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  (IntArray.full nums numsSize a)) |-- (  \<lceil>((Znth j a 0) < (Znth i a 0))\<rceil>\<^sub>p &&
  \<lceil>(j < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i a :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id523::int. (\<forall> q_id524::int. (((((0 <= p_id523) & (p_id523 < i)) & (i <= q_id524)) & (q_id524 < numsSize)) \<longrightarrow> ((Znth p_id523 a 0) <= (Znth q_id524 a 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j a :: (int list)) (Znth i a 0))\<rceil>\<^sub>p
  &&  ((nums + (i * sizeof(INT))) # INT |->_)
  ** (IntArray.missing_i nums i (0::int) numsSize a)))))"

abbreviation sortArray_partial_solve_wit_6 :: "bool" where
  "sortArray_partial_solve_wit_6 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (a::(int list)) (i::int) (j::int).
      (((Znth j a 0) < (Znth i a 0)) \<longrightarrow>
      (j < numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= numsSize) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l a) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i a :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  (IntArray.full nums numsSize (replace_Znth i (Znth j a 0) a :: (int list)))) |-- (  \<lceil>((Znth j a 0) < (Znth i a 0))\<rceil>\<^sub>p &&
  \<lceil>(j < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i a :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id527::int. (\<forall> q_id528::int. (((((0 <= p_id527) & (p_id527 < i)) & (i <= q_id528)) & (q_id528 < numsSize)) \<longrightarrow> ((Znth p_id527 a 0) <= (Znth q_id528 a 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j a :: (int list)) (Znth i a 0))\<rceil>\<^sub>p
  &&  ((nums + (j * sizeof(INT))) # INT |->_)
  ** (IntArray.missing_i nums j (0::int) numsSize (replace_Znth i (Znth j a 0) a :: (int list)))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "Zlength", "replace_Znth", "selection_minimum", "sublist", "ListLib.increasing", "(\<lambda>xs ys. mset xs = mset ys)", "IntArray.full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + selection_sort_goal_Operations 
+
  assumes proof_of_sortArray_safety_wit_1: "sortArray_safety_wit_1"
  and proof_of_sortArray_safety_wit_2: "sortArray_safety_wit_2"
  and proof_of_sortArray_safety_wit_3: "sortArray_safety_wit_3"
  and proof_of_sortArray_safety_wit_4: "sortArray_safety_wit_4"
  and proof_of_sortArray_safety_wit_5: "sortArray_safety_wit_5"
  and proof_of_sortArray_safety_wit_6: "sortArray_safety_wit_6"
  and proof_of_sortArray_safety_wit_7: "sortArray_safety_wit_7"
  and proof_of_sortArray_safety_wit_8: "sortArray_safety_wit_8"
  and proof_of_sortArray_safety_wit_9: "sortArray_safety_wit_9"
  and proof_of_sortArray_entail_wit_1: "sortArray_entail_wit_1"
  and proof_of_sortArray_entail_wit_2: "sortArray_entail_wit_2"
  and proof_of_sortArray_entail_wit_3_1: "sortArray_entail_wit_3_1"
  and proof_of_sortArray_entail_wit_3_2: "sortArray_entail_wit_3_2"
  and proof_of_sortArray_entail_wit_4: "sortArray_entail_wit_4"
  and proof_of_sortArray_return_wit_1: "sortArray_return_wit_1"
  and proof_of_sortArray_partial_solve_wit_1: "sortArray_partial_solve_wit_1"
  and proof_of_sortArray_partial_solve_wit_2: "sortArray_partial_solve_wit_2"
  and proof_of_sortArray_partial_solve_wit_3: "sortArray_partial_solve_wit_3"
  and proof_of_sortArray_partial_solve_wit_4: "sortArray_partial_solve_wit_4"
  and proof_of_sortArray_partial_solve_wit_5: "sortArray_partial_solve_wit_5"
  and proof_of_sortArray_partial_solve_wit_6: "sortArray_partial_solve_wit_6"

end
