theory bubble_sort_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "bubble_sort_lib"
begin

named_theorems bubble_sort_goal_vc_proofs "Primary VC proofs"

locale bubble_sort_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation sortArray_safety_wit_1 :: "bool" where
  "sortArray_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int).
      (((Zlength l) = numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** (IntArray.full nums numsSize l)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_2 :: "bool" where
  "sortArray_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int).
      ((numsSize > 1) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** (IntArray.full nums numsSize l)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_3 :: "bool" where
  "sortArray_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (i::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = (l1 @ l2)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l2)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= (Zlength l1)) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l2) \<longrightarrow>
      (prefix_suffix_sorted l1 l2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3)) |-- (  \<lceil>((numsSize - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (numsSize - 1))\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_4 :: "bool" where
  "sortArray_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (i::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = (l1 @ l2)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l2)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= (Zlength l1)) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l2) \<longrightarrow>
      (prefix_suffix_sorted l1 l2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_5 :: "bool" where
  "sortArray_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (i::int).
      ((i < (numsSize - 1)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = (l1 @ l2)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l2)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= (Zlength l1)) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l2) \<longrightarrow>
      (prefix_suffix_sorted l1 l2) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_6 :: "bool" where
  "sortArray_safety_wit_6 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3)) |-- (  \<lceil>((numsSize - i) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (numsSize - i))\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_7 :: "bool" where
  "sortArray_safety_wit_7 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_8 :: "bool" where
  "sortArray_safety_wit_8 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      ((1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_9 :: "bool" where
  "sortArray_safety_wit_9 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize l3)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_10 :: "bool" where
  "sortArray_safety_wit_10 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize l3)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_11 :: "bool" where
  "sortArray_safety_wit_11 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) > (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize l3)
  ** ((cenv_variable_address qcp_selected_env ''tmp'') # INT |-> (Znth j l3 0))
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_12 :: "bool" where
  "sortArray_safety_wit_12 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) > (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize l3)
  ** ((cenv_variable_address qcp_selected_env ''tmp'') # INT |-> (Znth j l3 0))
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_13 :: "bool" where
  "sortArray_safety_wit_13 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) > (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize (replace_Znth j (Znth (j + 1) l3 0) l3 :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''tmp'') # INT |-> (Znth j l3 0))
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_14 :: "bool" where
  "sortArray_safety_wit_14 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) > (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize (replace_Znth j (Znth (j + 1) l3 0) l3 :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''tmp'') # INT |-> (Znth j l3 0))
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_15 :: "bool" where
  "sortArray_safety_wit_15 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) > (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize (replace_Znth (j + 1) (Znth j l3 0) (replace_Znth j (Znth (j + 1) l3 0) l3 :: (int list)) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_16 :: "bool" where
  "sortArray_safety_wit_16 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) > (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize (replace_Znth (j + 1) (Znth j l3 0) (replace_Znth j (Znth (j + 1) l3 0) l3 :: (int list)) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_17 :: "bool" where
  "sortArray_safety_wit_17 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) <= (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize l3)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_18 :: "bool" where
  "sortArray_safety_wit_18 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) <= (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize l3)
  ** ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_19 :: "bool" where
  "sortArray_safety_wit_19 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((j + 1) >= (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation sortArray_safety_wit_20 :: "bool" where
  "sortArray_safety_wit_20 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((j + 1) >= (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''nums'') # PTR |-> nums)
  ** ((cenv_variable_address qcp_selected_env ''numsSize'') # INT |-> numsSize)
  ** ((cenv_variable_address qcp_selected_env ''returnSize'') # PTR |-> returnSize)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation sortArray_entail_wit_1 :: "bool" where
  "sortArray_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int).
      ((numsSize > 1) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (returnSize # INT |-> numsSize)) |-- (  EX l1::(int list). EX l2::(int list). EX l3::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(l3 = (l1 @ l2))\<rceil>\<^sub>p &&
  \<lceil>(numsSize = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(0 = (Zlength l2))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l3)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing l2)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted l1 l2)\<rceil>\<^sub>p
  &&  (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int).
      ((numsSize > 1) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((  TT && emp ) |-- (  EX l1::(int list). EX l2::(int list).
  \<lceil>(l = (l1 @ l2))\<rceil>\<^sub>p &&
  \<lceil>((Zlength l) = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(0 = (Zlength l2))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 < (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l (l1 @ l2))\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing l2)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted l1 l2)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation sortArray_entail_wit_2 :: "bool" where
  "sortArray_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (i::int).
      ((i < (numsSize - 1)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = (l1 @ l2)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l2)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= (Zlength l1)) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l2) \<longrightarrow>
      (prefix_suffix_sorted l1 l2) \<longrightarrow>
      ((  (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3)) |-- (  EX l1_2::(int list). EX l2_2::(int list). EX l3_2::(int list). EX l4::(int list). EX key::int.
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(l3_2 = ((l1_2 @ (key # l2_2)) @ l4))\<rceil>\<^sub>p &&
  \<lceil>(numsSize = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(i = (Zlength l4))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(i < (numsSize - 1))\<rceil>\<^sub>p &&
  \<lceil>(0 = (Zlength l1_2))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0 + 1) <= (numsSize - i))\<rceil>\<^sub>p &&
  \<lceil>((numsSize - i) = (Zlength (l1_2 @ (key # l2_2))))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l3_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing l4)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted (l1_2 @ (key # l2_2)) l4)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted l1_2 (key # ([] :: int list)))\<rceil>\<^sub>p
  &&  (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3_2)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (i::int).
      ((i < (numsSize - 1)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = (l1 @ l2)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l2)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= (Zlength l1)) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l2) \<longrightarrow>
      (prefix_suffix_sorted l1 l2) \<longrightarrow>
      ((  TT && emp ) |-- (  EX l1_2::(int list). EX l2_2::(int list). EX key::int.
  \<lceil>((l1 @ l2) = ((l1_2 @ (key # l2_2)) @ l2))\<rceil>\<^sub>p &&
  \<lceil>(0 = (Zlength l1_2))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0 + 1) <= ((Zlength l) - (Zlength l2)))\<rceil>\<^sub>p &&
  \<lceil>(((Zlength l) - (Zlength l2)) = (Zlength (l1_2 @ (key # l2_2))))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l ((l1_2 @ (key # l2_2)) @ l2))\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted (l1_2 @ (key # l2_2)) l2)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted l1_2 (key # ([] :: int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation sortArray_entail_wit_3_1 :: "bool" where
  "sortArray_entail_wit_3_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) > (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize (replace_Znth (j + 1) (Znth j l3 0) (replace_Znth j (Znth (j + 1) l3 0) l3 :: (int list)) :: (int list)))
  ** (returnSize # INT |-> numsSize)) |-- (  EX l1_2::(int list). EX l2_2::(int list). EX l3_2::(int list). EX l4_2::(int list). EX key_2::int.
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(l3_2 = ((l1_2 @ (key_2 # l2_2)) @ l4_2))\<rceil>\<^sub>p &&
  \<lceil>(numsSize = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(i = (Zlength l4_2))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(i < (numsSize - 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) = (Zlength l1_2))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(((j + 1) + 1) <= (numsSize - i))\<rceil>\<^sub>p &&
  \<lceil>((numsSize - i) = (Zlength (l1_2 @ (key_2 # l2_2))))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l3_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing l4_2)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted (l1_2 @ (key_2 # l2_2)) l4_2)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted l1_2 (key_2 # ([] :: int list)))\<rceil>\<^sub>p
  &&  (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3_2)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) > (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX l1_2::(int list). EX l2_2::(int list). EX key_2::int.
  \<lceil>((replace_Znth ((Zlength l1) + 1) (Znth (Zlength l1) ((l1 @ (key # l2)) @ l4) 0) (replace_Znth (Zlength l1) (Znth ((Zlength l1) + 1) ((l1 @ (key # l2)) @ l4) 0) ((l1 @ (key # l2)) @ l4) :: (int list)) :: (int list)) = ((l1_2 @ (key_2 # l2_2)) @ l4))\<rceil>\<^sub>p &&
  \<lceil>(((Zlength l1) + 1) = (Zlength l1_2))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((Zlength l1) + 1))\<rceil>\<^sub>p &&
  \<lceil>((((Zlength l1) + 1) + 1) <= ((Zlength l) - (Zlength l4)))\<rceil>\<^sub>p &&
  \<lceil>(((Zlength l) - (Zlength l4)) = (Zlength (l1_2 @ (key_2 # l2_2))))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l ((l1_2 @ (key_2 # l2_2)) @ l4))\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted (l1_2 @ (key_2 # l2_2)) l4)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted l1_2 (key_2 # ([] :: int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation sortArray_entail_wit_3_2 :: "bool" where
  "sortArray_entail_wit_3_2 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) <= (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize l3)
  ** (returnSize # INT |-> numsSize)) |-- (  EX l1_2::(int list). EX l2_2::(int list). EX l3_2::(int list). EX l4_2::(int list). EX key_2::int.
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(l3_2 = ((l1_2 @ (key_2 # l2_2)) @ l4_2))\<rceil>\<^sub>p &&
  \<lceil>(numsSize = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(i = (Zlength l4_2))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(i < (numsSize - 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) = (Zlength l1_2))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>(((j + 1) + 1) <= (numsSize - i))\<rceil>\<^sub>p &&
  \<lceil>((numsSize - i) = (Zlength (l1_2 @ (key_2 # l2_2))))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l3_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing l4_2)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted (l1_2 @ (key_2 # l2_2)) l4_2)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted l1_2 (key_2 # ([] :: int list)))\<rceil>\<^sub>p
  &&  (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3_2)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) <= (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((Zlength l4) = (Zlength l4))\<rceil>\<^sub>p &&
  \<lceil>(((Zlength l1) + 1) = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((Zlength l1) + 1))\<rceil>\<^sub>p &&
  \<lceil>((((Zlength l1) + 1) + 1) <= ((Zlength l) - (Zlength l4)))\<rceil>\<^sub>p &&
  \<lceil>(((Zlength l) - (Zlength l4)) = (Zlength (l1 @ (key # l2))))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l ((l1 @ (key # l2)) @ l4))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation sortArray_entail_wit_3_2_split_goal_1 :: "bool" where
  "sortArray_entail_wit_3_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) <= (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((Zlength l4) = (Zlength l4))))"

abbreviation sortArray_entail_wit_3_2_split_goal_2 :: "bool" where
  "sortArray_entail_wit_3_2_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) <= (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      (((Zlength l1) + 1) = (Zlength l1))))"

abbreviation sortArray_entail_wit_3_2_split_goal_3 :: "bool" where
  "sortArray_entail_wit_3_2_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) <= (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      (0 <= ((Zlength l1) + 1))))"

abbreviation sortArray_entail_wit_3_2_split_goal_4 :: "bool" where
  "sortArray_entail_wit_3_2_split_goal_4 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) <= (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((((Zlength l1) + 1) + 1) <= ((Zlength l) - (Zlength l4)))))"

abbreviation sortArray_entail_wit_3_2_split_goal_5 :: "bool" where
  "sortArray_entail_wit_3_2_split_goal_5 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) <= (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      (((Zlength l) - (Zlength l4)) = (Zlength (l1 @ (key # l2))))))"

abbreviation sortArray_entail_wit_3_2_split_goal_6 :: "bool" where
  "sortArray_entail_wit_3_2_split_goal_6 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) <= (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l ((l1 @ (key # l2)) @ l4))))"

abbreviation sortArray_entail_wit_4 :: "bool" where
  "sortArray_entail_wit_4 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((j + 1) >= (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3)) |-- (  EX l1_2::(int list). EX l2_2::(int list). EX l3_2::(int list).
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(l3_2 = (l1_2 @ l2_2))\<rceil>\<^sub>p &&
  \<lceil>(numsSize = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) = (Zlength l2_2))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength l1_2))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l3_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing l2_2)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted l1_2 l2_2)\<rceil>\<^sub>p
  &&  (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3_2)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((j + 1) >= (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((Zlength l4) + 1) = (Zlength l4))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((Zlength l4) + 1))\<rceil>\<^sub>p &&
  \<lceil>(((Zlength l4) + 1) < (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength (l1 @ (key # l2))))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l ((l1 @ (key # l2)) @ l4))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation sortArray_entail_wit_4_split_goal_1 :: "bool" where
  "sortArray_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((j + 1) >= (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      (((Zlength l4) + 1) = (Zlength l4))))"

abbreviation sortArray_entail_wit_4_split_goal_2 :: "bool" where
  "sortArray_entail_wit_4_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((j + 1) >= (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      (0 <= ((Zlength l4) + 1))))"

abbreviation sortArray_entail_wit_4_split_goal_3 :: "bool" where
  "sortArray_entail_wit_4_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((j + 1) >= (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      (((Zlength l4) + 1) < (Zlength l))))"

abbreviation sortArray_entail_wit_4_split_goal_4 :: "bool" where
  "sortArray_entail_wit_4_split_goal_4 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((j + 1) >= (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      (1 <= (Zlength (l1 @ (key # l2))))))"

abbreviation sortArray_entail_wit_4_split_goal_5 :: "bool" where
  "sortArray_entail_wit_4_split_goal_5 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((j + 1) >= (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l ((l1 @ (key # l2)) @ l4))))"

abbreviation sortArray_return_wit_1 :: "bool" where
  "sortArray_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (i::int).
      ((i >= (numsSize - 1)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = (l1 @ l2)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l2)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= (Zlength l1)) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l2) \<longrightarrow>
      (prefix_suffix_sorted l1 l2) \<longrightarrow>
      ((  (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3)) |-- (  EX l1_2::(int list).
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l1_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing l1_2)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l1_2)
  ** (returnSize # INT |-> numsSize)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (i::int).
      ((i >= (numsSize - 1)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = (l1 @ l2)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l2)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= (Zlength l1)) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l2) \<longrightarrow>
      (prefix_suffix_sorted l1 l2) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ListLib.increasing l3)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation sortArray_return_wit_1_split_goal_1 :: "bool" where
  "sortArray_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (i::int).
      ((i >= (numsSize - 1)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = (l1 @ l2)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l2)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (1 <= (Zlength l1)) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l2) \<longrightarrow>
      (prefix_suffix_sorted l1 l2) \<longrightarrow>
      (ListLib.increasing l3)))"

abbreviation sortArray_return_wit_2 :: "bool" where
  "sortArray_return_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int).
      ((numsSize <= 1) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((  (IntArray.full nums numsSize l)
  ** (returnSize # INT |-> numsSize)) |-- (  EX l1::(int list).
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l1)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing l1)\<rceil>\<^sub>p
  &&  (IntArray.full nums numsSize l1)
  ** (returnSize # INT |-> numsSize)))))) \<or>
(
(\<forall> (l::(int list)) (numsSize::int).
      ((numsSize <= 1) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ListLib.increasing l)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation sortArray_return_wit_2_split_goal_1 :: "bool" where
  "sortArray_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int).
      ((numsSize <= 1) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (ListLib.increasing l)))"

abbreviation sortArray_return_wit_2_split_goal_2 :: "bool" where
  "sortArray_return_wit_2_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (numsSize::int).
      ((numsSize <= 1) \<longrightarrow>
      ((Zlength l) = numsSize) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l)))"

abbreviation sortArray_partial_solve_wit_1 :: "bool" where
  "sortArray_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (returnSize # INT |-> numsSize)
  ** (IntArray.full nums numsSize l3)) |-- (  \<lceil>((j + 1) < (numsSize - i))\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(l3 = ((l1 @ (key # l2)) @ l4))\<rceil>\<^sub>p &&
  \<lceil>(numsSize = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(i = (Zlength l4))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(i < (numsSize - 1))\<rceil>\<^sub>p &&
  \<lceil>(j = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (numsSize - i))\<rceil>\<^sub>p &&
  \<lceil>((numsSize - i) = (Zlength (l1 @ (key # l2))))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l3)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing l4)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted (l1 @ (key # l2)) l4)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted l1 (key # ([] :: int list)))\<rceil>\<^sub>p
  &&  ((nums + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j l3 0))
  ** (IntArray.missing_i nums j (0::int) numsSize l3)
  ** (returnSize # INT |-> numsSize)))))"

abbreviation sortArray_partial_solve_wit_2 :: "bool" where
  "sortArray_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize l3)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>((j + 1) < (numsSize - i))\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(l3 = ((l1 @ (key # l2)) @ l4))\<rceil>\<^sub>p &&
  \<lceil>(numsSize = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(i = (Zlength l4))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(i < (numsSize - 1))\<rceil>\<^sub>p &&
  \<lceil>(j = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (numsSize - i))\<rceil>\<^sub>p &&
  \<lceil>((numsSize - i) = (Zlength (l1 @ (key # l2))))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l3)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing l4)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted (l1 @ (key # l2)) l4)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted l1 (key # ([] :: int list)))\<rceil>\<^sub>p
  &&  ((nums + ((j + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (j + 1) l3 0))
  ** (IntArray.missing_i nums (j + 1) (0::int) numsSize l3)
  ** (returnSize # INT |-> numsSize)))))"

abbreviation sortArray_partial_solve_wit_3 :: "bool" where
  "sortArray_partial_solve_wit_3 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) > (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize l3)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>((Znth j l3 0) > (Znth (j + 1) l3 0))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) < (numsSize - i))\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(l3 = ((l1 @ (key # l2)) @ l4))\<rceil>\<^sub>p &&
  \<lceil>(numsSize = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(i = (Zlength l4))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(i < (numsSize - 1))\<rceil>\<^sub>p &&
  \<lceil>(j = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (numsSize - i))\<rceil>\<^sub>p &&
  \<lceil>((numsSize - i) = (Zlength (l1 @ (key # l2))))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l3)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing l4)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted (l1 @ (key # l2)) l4)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted l1 (key # ([] :: int list)))\<rceil>\<^sub>p
  &&  ((nums + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j l3 0))
  ** (IntArray.missing_i nums j (0::int) numsSize l3)
  ** (returnSize # INT |-> numsSize)))))"

abbreviation sortArray_partial_solve_wit_4 :: "bool" where
  "sortArray_partial_solve_wit_4 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) > (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize l3)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>((Znth j l3 0) > (Znth (j + 1) l3 0))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) < (numsSize - i))\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(l3 = ((l1 @ (key # l2)) @ l4))\<rceil>\<^sub>p &&
  \<lceil>(numsSize = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(i = (Zlength l4))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(i < (numsSize - 1))\<rceil>\<^sub>p &&
  \<lceil>(j = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (numsSize - i))\<rceil>\<^sub>p &&
  \<lceil>((numsSize - i) = (Zlength (l1 @ (key # l2))))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l3)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing l4)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted (l1 @ (key # l2)) l4)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted l1 (key # ([] :: int list)))\<rceil>\<^sub>p
  &&  ((nums + ((j + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth (j + 1) l3 0))
  ** (IntArray.missing_i nums (j + 1) (0::int) numsSize l3)
  ** (returnSize # INT |-> numsSize)))))"

abbreviation sortArray_partial_solve_wit_5 :: "bool" where
  "sortArray_partial_solve_wit_5 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) > (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize l3)
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>((Znth j l3 0) > (Znth (j + 1) l3 0))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) < (numsSize - i))\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(l3 = ((l1 @ (key # l2)) @ l4))\<rceil>\<^sub>p &&
  \<lceil>(numsSize = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(i = (Zlength l4))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(i < (numsSize - 1))\<rceil>\<^sub>p &&
  \<lceil>(j = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (numsSize - i))\<rceil>\<^sub>p &&
  \<lceil>((numsSize - i) = (Zlength (l1 @ (key # l2))))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l3)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing l4)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted (l1 @ (key # l2)) l4)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted l1 (key # ([] :: int list)))\<rceil>\<^sub>p
  &&  ((nums + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i nums j (0::int) numsSize l3)
  ** (returnSize # INT |-> numsSize)))))"

abbreviation sortArray_partial_solve_wit_6 :: "bool" where
  "sortArray_partial_solve_wit_6 \<equiv>
    (\<forall> (l::(int list)) (nums::int) (numsSize::int) (returnSize::int) (l1::(int list)) (l2::(int list)) (l3::(int list)) (l4::(int list)) (key::int) (i::int) (j::int).
      (((Znth j l3 0) > (Znth (j + 1) l3 0)) \<longrightarrow>
      ((j + 1) < (numsSize - i)) \<longrightarrow>
      (1 <= numsSize) \<longrightarrow>
      (numsSize <= 50000) \<longrightarrow>
      (l3 = ((l1 @ (key # l2)) @ l4)) \<longrightarrow>
      (numsSize = (Zlength l)) \<longrightarrow>
      (i = (Zlength l4)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < numsSize) \<longrightarrow>
      (i < (numsSize - 1)) \<longrightarrow>
      (j = (Zlength l1)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      ((j + 1) <= (numsSize - i)) \<longrightarrow>
      ((numsSize - i) = (Zlength (l1 @ (key # l2)))) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) l l3) \<longrightarrow>
      (ListLib.increasing l4) \<longrightarrow>
      (prefix_suffix_sorted (l1 @ (key # l2)) l4) \<longrightarrow>
      (prefix_suffix_sorted l1 (key # ([] :: int list))) \<longrightarrow>
      ((  (IntArray.full nums numsSize (replace_Znth j (Znth (j + 1) l3 0) l3 :: (int list)))
  ** (returnSize # INT |-> numsSize)) |-- (  \<lceil>((Znth j l3 0) > (Znth (j + 1) l3 0))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) < (numsSize - i))\<rceil>\<^sub>p &&
  \<lceil>(1 <= numsSize)\<rceil>\<^sub>p &&
  \<lceil>(numsSize <= 50000)\<rceil>\<^sub>p &&
  \<lceil>(l3 = ((l1 @ (key # l2)) @ l4))\<rceil>\<^sub>p &&
  \<lceil>(numsSize = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(i = (Zlength l4))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < numsSize)\<rceil>\<^sub>p &&
  \<lceil>(i < (numsSize - 1))\<rceil>\<^sub>p &&
  \<lceil>(j = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (numsSize - i))\<rceil>\<^sub>p &&
  \<lceil>((numsSize - i) = (Zlength (l1 @ (key # l2))))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) l l3)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing l4)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted (l1 @ (key # l2)) l4)\<rceil>\<^sub>p &&
  \<lceil>(prefix_suffix_sorted l1 (key # ([] :: int list)))\<rceil>\<^sub>p
  &&  ((nums + ((j + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i nums (j + 1) (0::int) numsSize (replace_Znth j (Znth (j + 1) l3 0) l3 :: (int list)))
  ** (returnSize # INT |-> numsSize)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "replace_Znth", "prefix_suffix_sorted", "ListLib.increasing", "(\<lambda>xs ys. mset xs = mset ys)", "IntArray.full", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + bubble_sort_goal_Operations 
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
  and proof_of_sortArray_safety_wit_10: "sortArray_safety_wit_10"
  and proof_of_sortArray_safety_wit_11: "sortArray_safety_wit_11"
  and proof_of_sortArray_safety_wit_12: "sortArray_safety_wit_12"
  and proof_of_sortArray_safety_wit_13: "sortArray_safety_wit_13"
  and proof_of_sortArray_safety_wit_14: "sortArray_safety_wit_14"
  and proof_of_sortArray_safety_wit_15: "sortArray_safety_wit_15"
  and proof_of_sortArray_safety_wit_16: "sortArray_safety_wit_16"
  and proof_of_sortArray_safety_wit_17: "sortArray_safety_wit_17"
  and proof_of_sortArray_safety_wit_18: "sortArray_safety_wit_18"
  and proof_of_sortArray_safety_wit_19: "sortArray_safety_wit_19"
  and proof_of_sortArray_safety_wit_20: "sortArray_safety_wit_20"
  and proof_of_sortArray_entail_wit_1: "sortArray_entail_wit_1"
  and proof_of_sortArray_entail_wit_2: "sortArray_entail_wit_2"
  and proof_of_sortArray_entail_wit_3_1: "sortArray_entail_wit_3_1"
  and proof_of_sortArray_entail_wit_3_2: "sortArray_entail_wit_3_2"
  and proof_of_sortArray_entail_wit_4: "sortArray_entail_wit_4"
  and proof_of_sortArray_return_wit_1: "sortArray_return_wit_1"
  and proof_of_sortArray_return_wit_2: "sortArray_return_wit_2"
  and proof_of_sortArray_partial_solve_wit_1: "sortArray_partial_solve_wit_1"
  and proof_of_sortArray_partial_solve_wit_2: "sortArray_partial_solve_wit_2"
  and proof_of_sortArray_partial_solve_wit_3: "sortArray_partial_solve_wit_3"
  and proof_of_sortArray_partial_solve_wit_4: "sortArray_partial_solve_wit_4"
  and proof_of_sortArray_partial_solve_wit_5: "sortArray_partial_solve_wit_5"
  and proof_of_sortArray_partial_solve_wit_6: "sortArray_partial_solve_wit_6"

end
