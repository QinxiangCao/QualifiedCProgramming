theory optimized_selection_sort_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "optimized_selection_sort_lib"
begin

named_theorems optimized_selection_sort_goal_vc_proofs "Primary VC proofs"

locale optimized_selection_sort_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation optimized_selection_sort_safety_wit_1 :: "bool" where
  "optimized_selection_sort_safety_wit_1 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full a n input)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation optimized_selection_sort_safety_wit_2 :: "bool" where
  "optimized_selection_sort_safety_wit_2 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int).
      ((0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i < INT_MAX) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full a n cur)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation optimized_selection_sort_safety_wit_3 :: "bool" where
  "optimized_selection_sort_safety_wit_3 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int).
      ((0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i < INT_MAX) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full a n cur)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation optimized_selection_sort_safety_wit_4 :: "bool" where
  "optimized_selection_sort_safety_wit_4 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int).
      (((i + 1) < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i < INT_MAX) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''min_index'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full a n cur)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation optimized_selection_sort_safety_wit_5 :: "bool" where
  "optimized_selection_sort_safety_wit_5 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int).
      (((i + 1) < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i < INT_MAX) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''min_index'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full a n cur)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation optimized_selection_sort_safety_wit_6 :: "bool" where
  "optimized_selection_sort_safety_wit_6 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      (((Znth j cur 0) < (Znth min_index cur 0)) \<longrightarrow>
      (j < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  (IntArray.full a n cur)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''min_index'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation optimized_selection_sort_safety_wit_7 :: "bool" where
  "optimized_selection_sort_safety_wit_7 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      (((Znth j cur 0) < (Znth min_index cur 0)) \<longrightarrow>
      (j < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  (IntArray.full a n cur)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''min_index'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation optimized_selection_sort_safety_wit_8 :: "bool" where
  "optimized_selection_sort_safety_wit_8 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      (((Znth j cur 0) >= (Znth min_index cur 0)) \<longrightarrow>
      (j < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  (IntArray.full a n cur)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''min_index'') # INT |-> min_index)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation optimized_selection_sort_safety_wit_9 :: "bool" where
  "optimized_selection_sort_safety_wit_9 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      (((Znth j cur 0) >= (Znth min_index cur 0)) \<longrightarrow>
      (j < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  (IntArray.full a n cur)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''min_index'') # INT |-> min_index)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation optimized_selection_sort_safety_wit_10 :: "bool" where
  "optimized_selection_sort_safety_wit_10 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      ((min_index ~= i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation optimized_selection_sort_safety_wit_11 :: "bool" where
  "optimized_selection_sort_safety_wit_11 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      ((min_index ~= i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation optimized_selection_sort_safety_wit_12 :: "bool" where
  "optimized_selection_sort_safety_wit_12 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      ((min_index = i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full a n cur)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation optimized_selection_sort_safety_wit_13 :: "bool" where
  "optimized_selection_sort_safety_wit_13 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      ((min_index = i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full a n cur)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation optimized_selection_sort_entail_wit_1 :: "bool" where
  "optimized_selection_sort_entail_wit_1 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full a n input)) |-- (  EX cur::(int list). EX i::int.
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cur) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(i < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input cur)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i cur :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int)))))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full a n cur)))))) \<or>
(
(\<forall> (input::(int list)) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> p_id509::int. (\<forall> q_id510::int. (((((0 <= p_id509) & (p_id509 < 0)) & (0 <= q_id510)) & (q_id510 < n)) \<longrightarrow> ((Znth p_id509 input (0::int) :: int) <= (Znth q_id510 input (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) (0::int) input :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input input)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation optimized_selection_sort_entail_wit_1_split_goal_1 :: "bool" where
  "optimized_selection_sort_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < 0)) & (0 <= q)) & (q < n)) \<longrightarrow> ((Znth p input (0::int) :: int) <= (Znth q input (0::int) :: int)))))))"

abbreviation optimized_selection_sort_entail_wit_1_split_goal_2 :: "bool" where
  "optimized_selection_sort_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (input::(int list)) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) (0::int) input :: (int list)))))"

abbreviation optimized_selection_sort_entail_wit_1_split_goal_3 :: "bool" where
  "optimized_selection_sort_entail_wit_1_split_goal_3 \<equiv>
    (\<forall> (input::(int list)) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input input)))"

abbreviation optimized_selection_sort_entail_wit_2 :: "bool" where
  "optimized_selection_sort_entail_wit_2 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int).
      (((i + 1) < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i < INT_MAX) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |-> (i + 1))
  ** ((cenv_variable_address qcp_selected_env ''min_index'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (IntArray.full a n cur)) |-- (  EX cur_2::(int list). EX i_2::int. EX min_index::int. EX j::int.
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cur_2) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>((i_2 + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(i_2 <= min_index)\<rceil>\<^sub>p &&
  \<lceil>(min_index < j)\<rceil>\<^sub>p &&
  \<lceil>((i_2 + 1) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input cur_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i_2 cur_2 :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id515::int. (\<forall> q_id516::int. (((((0 <= p_id515) & (p_id515 < i_2)) & (i_2 <= q_id516)) & (q_id516 < n)) \<longrightarrow> ((Znth p_id515 cur_2 (0::int) :: int) <= (Znth q_id516 cur_2 (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i_2 j cur_2 :: (int list)) (Znth min_index cur_2 (0::int) :: int))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i_2)
  ** ((cenv_variable_address qcp_selected_env ''min_index'') # INT |-> min_index)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (IntArray.full a n cur_2)))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (cur::(int list)) (i::int).
      (((i + 1) < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i < INT_MAX) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p_id517::int. (\<forall> q_id518::int. (((((0 <= p_id517) & (p_id517 < i)) & (i <= q_id518)) & (q_id518 < n)) \<longrightarrow> ((Znth p_id517 cur (0::int) :: int) <= (Znth q_id518 cur (0::int) :: int))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(selection_minimum (sublist i (i + 1) cur :: (int list)) (Znth i cur (0::int) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation optimized_selection_sort_entail_wit_2_split_goal_1 :: "bool" where
  "optimized_selection_sort_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (cur::(int list)) (i::int).
      (((i + 1) < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i < INT_MAX) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i (i + 1) cur :: (int list)) (Znth i cur (0::int) :: int))))"

abbreviation optimized_selection_sort_entail_wit_3_1 :: "bool" where
  "optimized_selection_sort_entail_wit_3_1 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      (((Znth j cur 0) < (Znth min_index cur 0)) \<longrightarrow>
      (j < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  (IntArray.full a n cur)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''min_index'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> (j + 1))) |-- (  EX cur_2::(int list). EX i_2::int. EX min_index_2::int. EX j_2::int.
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cur_2) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>((i_2 + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(i_2 <= min_index_2)\<rceil>\<^sub>p &&
  \<lceil>(min_index_2 < j_2)\<rceil>\<^sub>p &&
  \<lceil>((i_2 + 1) <= j_2)\<rceil>\<^sub>p &&
  \<lceil>(j_2 <= n)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input cur_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i_2 cur_2 :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id523::int. (\<forall> q_id524::int. (((((0 <= p_id523) & (p_id523 < i_2)) & (i_2 <= q_id524)) & (q_id524 < n)) \<longrightarrow> ((Znth p_id523 cur_2 (0::int) :: int) <= (Znth q_id524 cur_2 (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i_2 j_2 cur_2 :: (int list)) (Znth min_index_2 cur_2 (0::int) :: int))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i_2)
  ** ((cenv_variable_address qcp_selected_env ''min_index'') # INT |-> min_index_2)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j_2)
  ** (IntArray.full a n cur_2)))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      (((Znth j cur 0) < (Znth min_index cur 0)) \<longrightarrow>
      (j < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p_id525::int. (\<forall> q_id526::int. (((((0 <= p_id525) & (p_id525 < i)) & (i <= q_id526)) & (q_id526 < n)) \<longrightarrow> ((Znth p_id525 cur (0::int) :: int) <= (Znth q_id526 cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(selection_minimum (sublist i (j + 1) cur :: (int list)) (Znth j cur (0::int) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation optimized_selection_sort_entail_wit_3_1_split_goal_1 :: "bool" where
  "optimized_selection_sort_entail_wit_3_1_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      (((Znth j cur 0) < (Znth min_index cur 0)) \<longrightarrow>
      (j < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      (selection_minimum (sublist i (j + 1) cur :: (int list)) (Znth j cur (0::int) :: int))))"

abbreviation optimized_selection_sort_entail_wit_3_2 :: "bool" where
  "optimized_selection_sort_entail_wit_3_2 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      (((Znth j cur 0) >= (Znth min_index cur 0)) \<longrightarrow>
      (j < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  (IntArray.full a n cur)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''min_index'') # INT |-> min_index)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> (j + 1))) |-- (  EX cur_2::(int list). EX i_2::int. EX min_index_2::int. EX j_2::int.
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cur_2) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>((i_2 + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(i_2 <= min_index_2)\<rceil>\<^sub>p &&
  \<lceil>(min_index_2 < j_2)\<rceil>\<^sub>p &&
  \<lceil>((i_2 + 1) <= j_2)\<rceil>\<^sub>p &&
  \<lceil>(j_2 <= n)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input cur_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i_2 cur_2 :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id531::int. (\<forall> q_id532::int. (((((0 <= p_id531) & (p_id531 < i_2)) & (i_2 <= q_id532)) & (q_id532 < n)) \<longrightarrow> ((Znth p_id531 cur_2 (0::int) :: int) <= (Znth q_id532 cur_2 (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i_2 j_2 cur_2 :: (int list)) (Znth min_index_2 cur_2 (0::int) :: int))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i_2)
  ** ((cenv_variable_address qcp_selected_env ''min_index'') # INT |-> min_index_2)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j_2)
  ** (IntArray.full a n cur_2)))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      (((Znth j cur 0) >= (Znth min_index cur 0)) \<longrightarrow>
      (j < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p_id533::int. (\<forall> q_id534::int. (((((0 <= p_id533) & (p_id533 < i)) & (i <= q_id534)) & (q_id534 < n)) \<longrightarrow> ((Znth p_id533 cur (0::int) :: int) <= (Znth q_id534 cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(selection_minimum (sublist i (j + 1) cur :: (int list)) (Znth min_index cur (0::int) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation optimized_selection_sort_entail_wit_3_2_split_goal_1 :: "bool" where
  "optimized_selection_sort_entail_wit_3_2_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      (((Znth j cur 0) >= (Znth min_index cur 0)) \<longrightarrow>
      (j < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      (selection_minimum (sublist i (j + 1) cur :: (int list)) (Znth min_index cur (0::int) :: int))))"

abbreviation optimized_selection_sort_entail_wit_4_1 :: "bool" where
  "optimized_selection_sort_entail_wit_4_1 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      ((min_index ~= i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> (i + 1))) |-- (  EX cur_2::(int list). EX i_2::int.
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cur_2) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>(i_2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(i_2 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input cur_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i_2 cur_2 :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id539::int. (\<forall> q_id540::int. (((((0 <= p_id539) & (p_id539 < i_2)) & (i_2 <= q_id540)) & (q_id540 < n)) \<longrightarrow> ((Znth p_id539 cur_2 (0::int) :: int) <= (Znth q_id540 cur_2 (0::int) :: int)))))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i_2)
  ** (IntArray.full a n cur_2)))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      (((Zlength (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list))) = n) \<longrightarrow>
      (min_index ~= i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p_id541::int. (\<forall> q_id542::int. (((((0 <= p_id541) & (p_id541 < i)) & (i <= q_id542)) & (q_id542 < n)) \<longrightarrow> ((Znth p_id541 cur (0::int) :: int) <= (Znth q_id542 cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> p_id543::int. (\<forall> q_id544::int. (((((0 <= p_id543) & (p_id543 < (i + 1))) & ((i + 1) <= q_id544)) & (q_id544 < n)) \<longrightarrow> ((Znth p_id543 (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list)) (0::int) :: int) <= (Znth q_id544 (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list)) (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) (i + 1) (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list)) :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation optimized_selection_sort_entail_wit_4_1_split_goal_1 :: "bool" where
  "optimized_selection_sort_entail_wit_4_1_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      (((Zlength (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list))) = n) \<longrightarrow>
      (min_index ~= i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      (\<forall> p_id547::int. (\<forall> q_id548::int. (((((0 <= p_id547) & (p_id547 < (i + 1))) & ((i + 1) <= q_id548)) & (q_id548 < n)) \<longrightarrow> ((Znth p_id547 (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list)) (0::int) :: int) <= (Znth q_id548 (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list)) (0::int) :: int)))))))"

abbreviation optimized_selection_sort_entail_wit_4_1_split_goal_2 :: "bool" where
  "optimized_selection_sort_entail_wit_4_1_split_goal_2 \<equiv>
    (\<forall> (input::(int list)) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      (((Zlength (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list))) = n) \<longrightarrow>
      (min_index ~= i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) (i + 1) (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list)) :: (int list)))))"

abbreviation optimized_selection_sort_entail_wit_4_1_split_goal_3 :: "bool" where
  "optimized_selection_sort_entail_wit_4_1_split_goal_3 \<equiv>
    (\<forall> (input::(int list)) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      (((Zlength (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list))) = n) \<longrightarrow>
      (min_index ~= i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list)))))"

abbreviation optimized_selection_sort_entail_wit_4_2 :: "bool" where
  "optimized_selection_sort_entail_wit_4_2 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      ((min_index = i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> (i + 1))
  ** (IntArray.full a n cur)) |-- (  EX cur_2::(int list). EX i_2::int.
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cur_2) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>(i_2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(i_2 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input cur_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i_2 cur_2 :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id555::int. (\<forall> q_id556::int. (((((0 <= p_id555) & (p_id555 < i_2)) & (i_2 <= q_id556)) & (q_id556 < n)) \<longrightarrow> ((Znth p_id555 cur_2 (0::int) :: int) <= (Znth q_id556 cur_2 (0::int) :: int)))))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i_2)
  ** (IntArray.full a n cur_2)))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      ((min_index = i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p_id557::int. (\<forall> q_id558::int. (((((0 <= p_id557) & (p_id557 < i)) & (i <= q_id558)) & (q_id558 < n)) \<longrightarrow> ((Znth p_id557 cur (0::int) :: int) <= (Znth q_id558 cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> p_id559::int. (\<forall> q_id560::int. (((((0 <= p_id559) & (p_id559 < (i + 1))) & ((i + 1) <= q_id560)) & (q_id560 < n)) \<longrightarrow> ((Znth p_id559 cur (0::int) :: int) <= (Znth q_id560 cur (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) (i + 1) cur :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation optimized_selection_sort_entail_wit_4_2_split_goal_1 :: "bool" where
  "optimized_selection_sort_entail_wit_4_2_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      ((min_index = i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      (\<forall> p_id563::int. (\<forall> q_id564::int. (((((0 <= p_id563) & (p_id563 < (i + 1))) & ((i + 1) <= q_id564)) & (q_id564 < n)) \<longrightarrow> ((Znth p_id563 cur (0::int) :: int) <= (Znth q_id564 cur (0::int) :: int)))))))"

abbreviation optimized_selection_sort_entail_wit_4_2_split_goal_2 :: "bool" where
  "optimized_selection_sort_entail_wit_4_2_split_goal_2 \<equiv>
    (\<forall> (input::(int list)) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      ((min_index = i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) (i + 1) cur :: (int list)))))"

abbreviation optimized_selection_sort_return_wit_1 :: "bool" where
  "optimized_selection_sort_return_wit_1 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int).
      (((i + 1) >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i < INT_MAX) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      ((  (IntArray.full a n cur)) |-- (  EX output::(int list).
  \<lceil>(optimized_selection_sort_result input output)\<rceil>\<^sub>p
  &&  (IntArray.full a n output)))))) \<or>
(
(\<forall> (input::(int list)) (n::int) (cur::(int list)) (i::int).
      (((i + 1) >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i < INT_MAX) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p_id569::int. (\<forall> q_id570::int. (((((0 <= p_id569) & (p_id569 < i)) & (i <= q_id570)) & (q_id570 < n)) \<longrightarrow> ((Znth p_id569 cur (0::int) :: int) <= (Znth q_id570 cur (0::int) :: int))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(optimized_selection_sort_result input cur)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation optimized_selection_sort_return_wit_1_split_goal_1 :: "bool" where
  "optimized_selection_sort_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (input::(int list)) (n::int) (cur::(int list)) (i::int).
      (((i + 1) >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i < INT_MAX) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (optimized_selection_sort_result input cur)))"

abbreviation optimized_selection_sort_partial_solve_wit_1 :: "bool" where
  "optimized_selection_sort_partial_solve_wit_1 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      ((j < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  (IntArray.full a n cur)) |-- (  \<lceil>(j < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cur) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(i <= min_index)\<rceil>\<^sub>p &&
  \<lceil>(min_index < j)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input cur)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i cur :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id575::int. (\<forall> q_id576::int. (((((0 <= p_id575) & (p_id575 < i)) & (i <= q_id576)) & (q_id576 < n)) \<longrightarrow> ((Znth p_id575 cur (0::int) :: int) <= (Znth q_id576 cur (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int))\<rceil>\<^sub>p
  &&  ((a + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth j cur 0))
  ** (IntArray.missing_i a j (0::int) n cur)))))"

abbreviation optimized_selection_sort_partial_solve_wit_2 :: "bool" where
  "optimized_selection_sort_partial_solve_wit_2 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      ((j < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  (IntArray.full a n cur)) |-- (  \<lceil>(j < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cur) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(i <= min_index)\<rceil>\<^sub>p &&
  \<lceil>(min_index < j)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input cur)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i cur :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id579::int. (\<forall> q_id580::int. (((((0 <= p_id579) & (p_id579 < i)) & (i <= q_id580)) & (q_id580 < n)) \<longrightarrow> ((Znth p_id579 cur (0::int) :: int) <= (Znth q_id580 cur (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int))\<rceil>\<^sub>p
  &&  ((a + (min_index * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth min_index cur 0))
  ** (IntArray.missing_i a min_index (0::int) n cur)))))"

abbreviation optimized_selection_sort_partial_solve_wit_3 :: "bool" where
  "optimized_selection_sort_partial_solve_wit_3 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      ((min_index ~= i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  (IntArray.full a n cur)) |-- (  \<lceil>(min_index ~= i)\<rceil>\<^sub>p &&
  \<lceil>(j >= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cur) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(i <= min_index)\<rceil>\<^sub>p &&
  \<lceil>(min_index < j)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input cur)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i cur :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id583::int. (\<forall> q_id584::int. (((((0 <= p_id583) & (p_id583 < i)) & (i <= q_id584)) & (q_id584 < n)) \<longrightarrow> ((Znth p_id583 cur (0::int) :: int) <= (Znth q_id584 cur (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i cur 0))
  ** (IntArray.missing_i a i (0::int) n cur)))))"

abbreviation optimized_selection_sort_partial_solve_wit_4 :: "bool" where
  "optimized_selection_sort_partial_solve_wit_4 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      ((min_index ~= i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  (IntArray.full a n cur)) |-- (  \<lceil>(min_index ~= i)\<rceil>\<^sub>p &&
  \<lceil>(j >= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cur) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(i <= min_index)\<rceil>\<^sub>p &&
  \<lceil>(min_index < j)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input cur)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i cur :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id587::int. (\<forall> q_id588::int. (((((0 <= p_id587) & (p_id587 < i)) & (i <= q_id588)) & (q_id588 < n)) \<longrightarrow> ((Znth p_id587 cur (0::int) :: int) <= (Znth q_id588 cur (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int))\<rceil>\<^sub>p
  &&  ((a + (min_index * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth min_index cur 0))
  ** (IntArray.missing_i a min_index (0::int) n cur)))))"

abbreviation optimized_selection_sort_partial_solve_wit_5 :: "bool" where
  "optimized_selection_sort_partial_solve_wit_5 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      ((min_index ~= i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  (IntArray.full a n cur)) |-- (  \<lceil>(min_index ~= i)\<rceil>\<^sub>p &&
  \<lceil>(j >= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cur) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(i <= min_index)\<rceil>\<^sub>p &&
  \<lceil>(min_index < j)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input cur)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i cur :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id591::int. (\<forall> q_id592::int. (((((0 <= p_id591) & (p_id591 < i)) & (i <= q_id592)) & (q_id592 < n)) \<longrightarrow> ((Znth p_id591 cur (0::int) :: int) <= (Znth q_id592 cur (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i a i (0::int) n cur)))))"

abbreviation optimized_selection_sort_partial_solve_wit_6 :: "bool" where
  "optimized_selection_sort_partial_solve_wit_6 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int) (cur::(int list)) (i::int) (min_index::int) (j::int).
      ((min_index ~= i) \<longrightarrow>
      (j >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((Zlength cur) = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (i <= min_index) \<longrightarrow>
      (min_index < j) \<longrightarrow>
      ((i + 1) <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      ((\<lambda>xs ys. mset xs = mset ys) input cur) \<longrightarrow>
      (ListLib.increasing (sublist (0::int) i cur :: (int list))) \<longrightarrow>
      (\<forall> p::int. (\<forall> q::int. (((((0 <= p) & (p < i)) & (i <= q)) & (q < n)) \<longrightarrow> ((Znth p cur (0::int) :: int) <= (Znth q cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (Znth min_index cur 0) cur :: (int list)))) |-- (  \<lceil>(min_index ~= i)\<rceil>\<^sub>p &&
  \<lceil>(j >= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cur) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(i <= min_index)\<rceil>\<^sub>p &&
  \<lceil>(min_index < j)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input cur)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i cur :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id595::int. (\<forall> q_id596::int. (((((0 <= p_id595) & (p_id595 < i)) & (i <= q_id596)) & (q_id596 < n)) \<longrightarrow> ((Znth p_id595 cur (0::int) :: int) <= (Znth q_id596 cur (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int))\<rceil>\<^sub>p
  &&  ((a + (min_index * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i a min_index (0::int) n (replace_Znth i (Znth min_index cur 0) cur :: (int list)))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "optimized_selection_sort_result", "replace_Znth", "selection_minimum", "Znth", "sublist", "ListLib.increasing", "(\<lambda>xs ys. mset xs = mset ys)", "IntArray.full", "Zlength", "INT_MAX"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + optimized_selection_sort_goal_Operations 
+
  assumes proof_of_optimized_selection_sort_safety_wit_1: "optimized_selection_sort_safety_wit_1"
  and proof_of_optimized_selection_sort_safety_wit_2: "optimized_selection_sort_safety_wit_2"
  and proof_of_optimized_selection_sort_safety_wit_3: "optimized_selection_sort_safety_wit_3"
  and proof_of_optimized_selection_sort_safety_wit_4: "optimized_selection_sort_safety_wit_4"
  and proof_of_optimized_selection_sort_safety_wit_5: "optimized_selection_sort_safety_wit_5"
  and proof_of_optimized_selection_sort_safety_wit_6: "optimized_selection_sort_safety_wit_6"
  and proof_of_optimized_selection_sort_safety_wit_7: "optimized_selection_sort_safety_wit_7"
  and proof_of_optimized_selection_sort_safety_wit_8: "optimized_selection_sort_safety_wit_8"
  and proof_of_optimized_selection_sort_safety_wit_9: "optimized_selection_sort_safety_wit_9"
  and proof_of_optimized_selection_sort_safety_wit_10: "optimized_selection_sort_safety_wit_10"
  and proof_of_optimized_selection_sort_safety_wit_11: "optimized_selection_sort_safety_wit_11"
  and proof_of_optimized_selection_sort_safety_wit_12: "optimized_selection_sort_safety_wit_12"
  and proof_of_optimized_selection_sort_safety_wit_13: "optimized_selection_sort_safety_wit_13"
  and proof_of_optimized_selection_sort_entail_wit_1: "optimized_selection_sort_entail_wit_1"
  and proof_of_optimized_selection_sort_entail_wit_2: "optimized_selection_sort_entail_wit_2"
  and proof_of_optimized_selection_sort_entail_wit_3_1: "optimized_selection_sort_entail_wit_3_1"
  and proof_of_optimized_selection_sort_entail_wit_3_2: "optimized_selection_sort_entail_wit_3_2"
  and proof_of_optimized_selection_sort_entail_wit_4_1: "optimized_selection_sort_entail_wit_4_1"
  and proof_of_optimized_selection_sort_entail_wit_4_2: "optimized_selection_sort_entail_wit_4_2"
  and proof_of_optimized_selection_sort_return_wit_1: "optimized_selection_sort_return_wit_1"
  and proof_of_optimized_selection_sort_partial_solve_wit_1: "optimized_selection_sort_partial_solve_wit_1"
  and proof_of_optimized_selection_sort_partial_solve_wit_2: "optimized_selection_sort_partial_solve_wit_2"
  and proof_of_optimized_selection_sort_partial_solve_wit_3: "optimized_selection_sort_partial_solve_wit_3"
  and proof_of_optimized_selection_sort_partial_solve_wit_4: "optimized_selection_sort_partial_solve_wit_4"
  and proof_of_optimized_selection_sort_partial_solve_wit_5: "optimized_selection_sort_partial_solve_wit_5"
  and proof_of_optimized_selection_sort_partial_solve_wit_6: "optimized_selection_sort_partial_solve_wit_6"

end
