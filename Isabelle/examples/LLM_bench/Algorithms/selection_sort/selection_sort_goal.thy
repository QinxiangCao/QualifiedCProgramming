theory selection_sort_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "selection_sort_lib"
begin

named_theorems selection_sort_goal_vc_proofs "Primary VC proofs"

locale selection_sort_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation sortArray_safety_wit_1 :: "bool" where
  "sortArray_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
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
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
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
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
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
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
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
      ((  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full nums numsSize a)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation sortArray_entail_wit_1 :: "bool" where
  "sortArray_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** (IntArray.full nums numsSize l)) |-- (  EX a::(int list). EX i::int.
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i a :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < numsSize)) \<longrightarrow> ((Znth p a 0) <= (Znth q a 0)))))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full nums numsSize a)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int).
      (((Zlength l) = numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> p_id496::int. (\<forall> q_id497::int. (((((0 <= p_id496) & (p_id496 < 0)) & (0 <= q_id497)) & (q_id497 < numsSize)) \<longrightarrow> ((Znth p_id496 l 0) <= (Znth q_id497 l 0)))))\<rceil>\<^sub>p &&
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
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |-> (i + 1))
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full nums numsSize a)) |-- (  EX a_2::(int list). EX i_2::int. EX j::int.
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>(i_2 < numsSize)\<rceil>\<^sub>p &&
  \<lceil>((i_2 + 1) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i_2 a_2 :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id502::int. (\<forall> q_id503::int. (((((0 <= p_id502) & (p_id502 < i_2)) & (i_2 <= q_id503)) & (q_id503 < numsSize)) \<longrightarrow> ((Znth p_id502 a_2 0) <= (Znth q_id503 a_2 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i_2 j a_2 :: (int list)) (Znth i_2 a_2 0))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i_2)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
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
      (\<forall> p_id504::int. (\<forall> q_id505::int. (((((0 <= p_id504) & (p_id504 < i)) & (i <= q_id505)) & (q_id505 < numsSize)) \<longrightarrow> ((Znth p_id504 a 0) <= (Znth q_id505 a 0))))) \<longrightarrow>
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
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> (j + 1))) |-- (  EX a_2::(int list). EX i_2::int. EX j_2::int.
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>(i_2 < numsSize)\<rceil>\<^sub>p &&
  \<lceil>((i_2 + 1) <= j_2)\<rceil>\<^sub>p &&
  \<lceil>(j_2 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i_2 a_2 :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id510::int. (\<forall> q_id511::int. (((((0 <= p_id510) & (p_id510 < i_2)) & (i_2 <= q_id511)) & (q_id511 < numsSize)) \<longrightarrow> ((Znth p_id510 a_2 0) <= (Znth q_id511 a_2 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i_2 j_2 a_2 :: (int list)) (Znth i_2 a_2 0))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i_2)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j_2)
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
      (\<forall> p_id512::int. (\<forall> q_id513::int. (((((0 <= p_id512) & (p_id512 < i)) & (i <= q_id513)) & (q_id513 < numsSize)) \<longrightarrow> ((Znth p_id512 a 0) <= (Znth q_id513 a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(selection_minimum (sublist i (j + 1) (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) :: (int list)) (Znth i (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) 0))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id514::int. (\<forall> q_id515::int. (((((0 <= p_id514) & (p_id514 < i)) & (i <= q_id515)) & (q_id515 < numsSize)) \<longrightarrow> ((Znth p_id514 (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) 0) <= (Znth q_id515 (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) 0)))))\<rceil>\<^sub>p &&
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
      (\<forall> p_id520::int. (\<forall> q_id521::int. (((((0 <= p_id520) & (p_id520 < i)) & (i <= q_id521)) & (q_id521 < numsSize)) \<longrightarrow> ((Znth p_id520 (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) 0) <= (Znth q_id521 (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a :: (int list)) :: (int list)) 0)))))))"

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
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> (j + 1))) |-- (  EX a_2::(int list). EX i_2::int. EX j_2::int.
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>(i_2 < numsSize)\<rceil>\<^sub>p &&
  \<lceil>((i_2 + 1) <= j_2)\<rceil>\<^sub>p &&
  \<lceil>(j_2 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i_2 a_2 :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id528::int. (\<forall> q_id529::int. (((((0 <= p_id528) & (p_id528 < i_2)) & (i_2 <= q_id529)) & (q_id529 < numsSize)) \<longrightarrow> ((Znth p_id528 a_2 0) <= (Znth q_id529 a_2 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i_2 j_2 a_2 :: (int list)) (Znth i_2 a_2 0))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i_2)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j_2)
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
      (\<forall> p_id530::int. (\<forall> q_id531::int. (((((0 <= p_id530) & (p_id530 < i)) & (i <= q_id531)) & (q_id531 < numsSize)) \<longrightarrow> ((Znth p_id530 a 0) <= (Znth q_id531 a 0))))) \<longrightarrow>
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
      ((  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> (i + 1))
  ** (IntArray.full nums numsSize a)) |-- (  EX a_2::(int list). EX i_2::int.
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>(i_2 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l a_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i_2 a_2 :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id536::int. (\<forall> q_id537::int. (((((0 <= p_id536) & (p_id536 < i_2)) & (i_2 <= q_id537)) & (q_id537 < numsSize)) \<longrightarrow> ((Znth p_id536 a_2 0) <= (Znth q_id537 a_2 0)))))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i_2)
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
      (\<forall> p_id538::int. (\<forall> q_id539::int. (((((0 <= p_id538) & (p_id538 < i)) & (i <= q_id539)) & (q_id539 < numsSize)) \<longrightarrow> ((Znth p_id538 a 0) <= (Znth q_id539 a 0))))) \<longrightarrow>
      (selection_minimum (sublist i j a :: (int list)) (Znth i a 0)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> p_id540::int. (\<forall> q_id541::int. (((((0 <= p_id540) & (p_id540 < (i + 1))) & ((i + 1) <= q_id541)) & (q_id541 < numsSize)) \<longrightarrow> ((Znth p_id540 a 0) <= (Znth q_id541 a 0)))))\<rceil>\<^sub>p &&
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
      (\<forall> p_id544::int. (\<forall> q_id545::int. (((((0 <= p_id544) & (p_id544 < (i + 1))) & ((i + 1) <= q_id545)) & (q_id545 < numsSize)) \<longrightarrow> ((Znth p_id544 a 0) <= (Znth q_id545 a 0)))))))"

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
      (\<forall> p_id550::int. (\<forall> q_id551::int. (((((0 <= p_id550) & (p_id550 < i)) & (i <= q_id551)) & (q_id551 < numsSize)) \<longrightarrow> ((Znth p_id550 a 0) <= (Znth q_id551 a 0))))) \<longrightarrow>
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
  \<lceil>(\<forall> p_id556::int. (\<forall> q_id557::int. (((((0 <= p_id556) & (p_id556 < i)) & (i <= q_id557)) & (q_id557 < numsSize)) \<longrightarrow> ((Znth p_id556 a 0) <= (Znth q_id557 a 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j a :: (int list)) (Znth i a 0))\<rceil>\<^sub>p
  &&  ((nums + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j a 0))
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
  \<lceil>(\<forall> p_id560::int. (\<forall> q_id561::int. (((((0 <= p_id560) & (p_id560 < i)) & (i <= q_id561)) & (q_id561 < numsSize)) \<longrightarrow> ((Znth p_id560 a 0) <= (Znth q_id561 a 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j a :: (int list)) (Znth i a 0))\<rceil>\<^sub>p
  &&  ((nums + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i a 0))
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
  \<lceil>(\<forall> p_id564::int. (\<forall> q_id565::int. (((((0 <= p_id564) & (p_id564 < i)) & (i <= q_id565)) & (q_id565 < numsSize)) \<longrightarrow> ((Znth p_id564 a 0) <= (Znth q_id565 a 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j a :: (int list)) (Znth i a 0))\<rceil>\<^sub>p
  &&  ((nums + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i a 0))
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
  \<lceil>(\<forall> p_id568::int. (\<forall> q_id569::int. (((((0 <= p_id568) & (p_id568 < i)) & (i <= q_id569)) & (q_id569 < numsSize)) \<longrightarrow> ((Znth p_id568 a 0) <= (Znth q_id569 a 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j a :: (int list)) (Znth i a 0))\<rceil>\<^sub>p
  &&  ((nums + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j a 0))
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
  \<lceil>(\<forall> p_id572::int. (\<forall> q_id573::int. (((((0 <= p_id572) & (p_id572 < i)) & (i <= q_id573)) & (q_id573 < numsSize)) \<longrightarrow> ((Znth p_id572 a 0) <= (Znth q_id573 a 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j a :: (int list)) (Znth i a 0))\<rceil>\<^sub>p
  &&  ((nums + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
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
  \<lceil>(\<forall> p_id576::int. (\<forall> q_id577::int. (((((0 <= p_id576) & (p_id576 < i)) & (i <= q_id577)) & (q_id577 < numsSize)) \<longrightarrow> ((Znth p_id576 a 0) <= (Znth q_id577 a 0)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j a :: (int list)) (Znth i a 0))\<rceil>\<^sub>p
  &&  ((nums + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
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
