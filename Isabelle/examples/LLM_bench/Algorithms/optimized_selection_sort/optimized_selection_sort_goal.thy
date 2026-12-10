theory optimized_selection_sort_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "optimized_selection_sort_lib"
begin

named_theorems optimized_selection_sort_goal_vc_proofs "Primary VC proofs"

locale optimized_selection_sort_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation optimized_selection_sort_safety_wit_1 :: "bool" where
  "optimized_selection_sort_safety_wit_1 \<equiv>
    (\<forall> (input::(int list)) (a::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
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
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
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
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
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
      ((  (&(''j'') # INT |->_)
  ** (&(''min_index'') # INT |-> i)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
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
      ((  (&(''j'') # INT |->_)
  ** (&(''min_index'') # INT |-> i)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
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
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''min_index'') # INT |-> j)
  ** (&(''j'') # INT |-> j)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''min_index'') # INT |-> j)
  ** (&(''j'') # INT |-> j)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''min_index'') # INT |-> min_index)
  ** (&(''j'') # INT |-> j)) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''min_index'') # INT |-> min_index)
  ** (&(''j'') # INT |-> j)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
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
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (IntArray.full a n cur)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation optimized_selection_sort_entail_wit_1 :: "bool" where
  "optimized_selection_sort_entail_wit_1 \<equiv>
    (
(\<forall> (input::(int list)) (a::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((  (&(''i'') # INT |-> 0)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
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
  &&  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (IntArray.full a n cur)))))) \<or>
(
(\<forall> (input::(int list)) (n::int).
      ((0 <= n) \<longrightarrow>
      (n <= INT_MAX) \<longrightarrow>
      ((Zlength input) = n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> p_id460::int. (\<forall> q_id461::int. (((((0 <= p_id460) & (p_id460 < 0)) & (0 <= q_id461)) & (q_id461 < n)) \<longrightarrow> ((Znth p_id460 input (0::int) :: int) <= (Znth q_id461 input (0::int) :: int)))))\<rceil>\<^sub>p &&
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
      ((  (&(''j'') # INT |-> (i + 1))
  ** (&(''min_index'') # INT |-> i)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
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
  \<lceil>(\<forall> p_id466::int. (\<forall> q_id467::int. (((((0 <= p_id466) & (p_id466 < i_2)) & (i_2 <= q_id467)) & (q_id467 < n)) \<longrightarrow> ((Znth p_id466 cur_2 (0::int) :: int) <= (Znth q_id467 cur_2 (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i_2 j cur_2 :: (int list)) (Znth min_index cur_2 (0::int) :: int))\<rceil>\<^sub>p
  &&  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i_2)
  ** (&(''min_index'') # INT |-> min_index)
  ** (&(''j'') # INT |-> j)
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
      (\<forall> p_id468::int. (\<forall> q_id469::int. (((((0 <= p_id468) & (p_id468 < i)) & (i <= q_id469)) & (q_id469 < n)) \<longrightarrow> ((Znth p_id468 cur (0::int) :: int) <= (Znth q_id469 cur (0::int) :: int))))) \<longrightarrow>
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
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''min_index'') # INT |-> j)
  ** (&(''j'') # INT |-> (j + 1))) |-- (  EX cur_2::(int list). EX i_2::int. EX min_index_2::int. EX j_2::int.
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
  \<lceil>(\<forall> p_id474::int. (\<forall> q_id475::int. (((((0 <= p_id474) & (p_id474 < i_2)) & (i_2 <= q_id475)) & (q_id475 < n)) \<longrightarrow> ((Znth p_id474 cur_2 (0::int) :: int) <= (Znth q_id475 cur_2 (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i_2 j_2 cur_2 :: (int list)) (Znth min_index_2 cur_2 (0::int) :: int))\<rceil>\<^sub>p
  &&  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i_2)
  ** (&(''min_index'') # INT |-> min_index_2)
  ** (&(''j'') # INT |-> j_2)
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
      (\<forall> p_id476::int. (\<forall> q_id477::int. (((((0 <= p_id476) & (p_id476 < i)) & (i <= q_id477)) & (q_id477 < n)) \<longrightarrow> ((Znth p_id476 cur (0::int) :: int) <= (Znth q_id477 cur (0::int) :: int))))) \<longrightarrow>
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
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''min_index'') # INT |-> min_index)
  ** (&(''j'') # INT |-> (j + 1))) |-- (  EX cur_2::(int list). EX i_2::int. EX min_index_2::int. EX j_2::int.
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
  \<lceil>(\<forall> p_id482::int. (\<forall> q_id483::int. (((((0 <= p_id482) & (p_id482 < i_2)) & (i_2 <= q_id483)) & (q_id483 < n)) \<longrightarrow> ((Znth p_id482 cur_2 (0::int) :: int) <= (Znth q_id483 cur_2 (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i_2 j_2 cur_2 :: (int list)) (Znth min_index_2 cur_2 (0::int) :: int))\<rceil>\<^sub>p
  &&  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i_2)
  ** (&(''min_index'') # INT |-> min_index_2)
  ** (&(''j'') # INT |-> j_2)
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
      (\<forall> p_id484::int. (\<forall> q_id485::int. (((((0 <= p_id484) & (p_id484 < i)) & (i <= q_id485)) & (q_id485 < n)) \<longrightarrow> ((Znth p_id484 cur (0::int) :: int) <= (Znth q_id485 cur (0::int) :: int))))) \<longrightarrow>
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
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> (i + 1))) |-- (  EX cur_2::(int list). EX i_2::int.
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((Zlength input) = n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength cur_2) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i_2)\<rceil>\<^sub>p &&
  \<lceil>(i_2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(i_2 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((\<lambda>xs ys. mset xs = mset ys) input cur_2)\<rceil>\<^sub>p &&
  \<lceil>(ListLib.increasing (sublist (0::int) i_2 cur_2 :: (int list)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> p_id490::int. (\<forall> q_id491::int. (((((0 <= p_id490) & (p_id490 < i_2)) & (i_2 <= q_id491)) & (q_id491 < n)) \<longrightarrow> ((Znth p_id490 cur_2 (0::int) :: int) <= (Znth q_id491 cur_2 (0::int) :: int)))))\<rceil>\<^sub>p
  &&  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i_2)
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
      (\<forall> p_id492::int. (\<forall> q_id493::int. (((((0 <= p_id492) & (p_id492 < i)) & (i <= q_id493)) & (q_id493 < n)) \<longrightarrow> ((Znth p_id492 cur (0::int) :: int) <= (Znth q_id493 cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> p_id494::int. (\<forall> q_id495::int. (((((0 <= p_id494) & (p_id494 < (i + 1))) & ((i + 1) <= q_id495)) & (q_id495 < n)) \<longrightarrow> ((Znth p_id494 (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list)) (0::int) :: int) <= (Znth q_id495 (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list)) (0::int) :: int)))))\<rceil>\<^sub>p &&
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
      (\<forall> p_id498::int. (\<forall> q_id499::int. (((((0 <= p_id498) & (p_id498 < (i + 1))) & ((i + 1) <= q_id499)) & (q_id499 < n)) \<longrightarrow> ((Znth p_id498 (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list)) (0::int) :: int) <= (Znth q_id499 (replace_Znth min_index (Znth i cur 0) (replace_Znth i (Znth min_index cur 0) cur :: (int list)) :: (int list)) (0::int) :: int)))))))"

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
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> (i + 1))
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
  \<lceil>(\<forall> p_id506::int. (\<forall> q_id507::int. (((((0 <= p_id506) & (p_id506 < i_2)) & (i_2 <= q_id507)) & (q_id507 < n)) \<longrightarrow> ((Znth p_id506 cur_2 (0::int) :: int) <= (Znth q_id507 cur_2 (0::int) :: int)))))\<rceil>\<^sub>p
  &&  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i_2)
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
      (\<forall> p_id508::int. (\<forall> q_id509::int. (((((0 <= p_id508) & (p_id508 < i)) & (i <= q_id509)) & (q_id509 < n)) \<longrightarrow> ((Znth p_id508 cur (0::int) :: int) <= (Znth q_id509 cur (0::int) :: int))))) \<longrightarrow>
      (selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> p_id510::int. (\<forall> q_id511::int. (((((0 <= p_id510) & (p_id510 < (i + 1))) & ((i + 1) <= q_id511)) & (q_id511 < n)) \<longrightarrow> ((Znth p_id510 cur (0::int) :: int) <= (Znth q_id511 cur (0::int) :: int)))))\<rceil>\<^sub>p &&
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
      (\<forall> p_id514::int. (\<forall> q_id515::int. (((((0 <= p_id514) & (p_id514 < (i + 1))) & ((i + 1) <= q_id515)) & (q_id515 < n)) \<longrightarrow> ((Znth p_id514 cur (0::int) :: int) <= (Znth q_id515 cur (0::int) :: int)))))))"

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
      (\<forall> p_id520::int. (\<forall> q_id521::int. (((((0 <= p_id520) & (p_id520 < i)) & (i <= q_id521)) & (q_id521 < n)) \<longrightarrow> ((Znth p_id520 cur (0::int) :: int) <= (Znth q_id521 cur (0::int) :: int))))) \<longrightarrow>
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
  \<lceil>(\<forall> p_id526::int. (\<forall> q_id527::int. (((((0 <= p_id526) & (p_id526 < i)) & (i <= q_id527)) & (q_id527 < n)) \<longrightarrow> ((Znth p_id526 cur (0::int) :: int) <= (Znth q_id527 cur (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int))\<rceil>\<^sub>p
  &&  ((a + (j * sizeof(INT))) # INT |-> (Znth j cur 0))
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
  \<lceil>(\<forall> p_id530::int. (\<forall> q_id531::int. (((((0 <= p_id530) & (p_id530 < i)) & (i <= q_id531)) & (q_id531 < n)) \<longrightarrow> ((Znth p_id530 cur (0::int) :: int) <= (Znth q_id531 cur (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int))\<rceil>\<^sub>p
  &&  ((a + (min_index * sizeof(INT))) # INT |-> (Znth min_index cur 0))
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
  \<lceil>(\<forall> p_id534::int. (\<forall> q_id535::int. (((((0 <= p_id534) & (p_id534 < i)) & (i <= q_id535)) & (q_id535 < n)) \<longrightarrow> ((Znth p_id534 cur (0::int) :: int) <= (Znth q_id535 cur (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i cur 0))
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
  \<lceil>(\<forall> p_id538::int. (\<forall> q_id539::int. (((((0 <= p_id538) & (p_id538 < i)) & (i <= q_id539)) & (q_id539 < n)) \<longrightarrow> ((Znth p_id538 cur (0::int) :: int) <= (Znth q_id539 cur (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int))\<rceil>\<^sub>p
  &&  ((a + (min_index * sizeof(INT))) # INT |-> (Znth min_index cur 0))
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
  \<lceil>(\<forall> p_id542::int. (\<forall> q_id543::int. (((((0 <= p_id542) & (p_id542 < i)) & (i <= q_id543)) & (q_id543 < n)) \<longrightarrow> ((Znth p_id542 cur (0::int) :: int) <= (Znth q_id543 cur (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |->_)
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
  \<lceil>(\<forall> p_id546::int. (\<forall> q_id547::int. (((((0 <= p_id546) & (p_id546 < i)) & (i <= q_id547)) & (q_id547 < n)) \<longrightarrow> ((Znth p_id546 cur (0::int) :: int) <= (Znth q_id547 cur (0::int) :: int)))))\<rceil>\<^sub>p &&
  \<lceil>(selection_minimum (sublist i j cur :: (int list)) (Znth min_index cur (0::int) :: int))\<rceil>\<^sub>p
  &&  ((a + (min_index * sizeof(INT))) # INT |->_)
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
