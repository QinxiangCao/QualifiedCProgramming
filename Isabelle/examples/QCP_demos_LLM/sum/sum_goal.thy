theory sum_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "AUXLib.ListLib"
begin

named_theorems sum_goal_vc_proofs "Primary VC proofs"

locale sum_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

local_setup \<open>Printer_External_Syntax.bind [("sum", "ListLib.sum")]\<close>

abbreviation arr_sum_safety_wit_1 :: "bool" where
  "arr_sum_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''n'') # INT |-> n)
  ** (&(''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_safety_wit_2 :: "bool" where
  "arr_sum_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (&(''ret'') # INT |->_)
  ** (&(''i'') # INT |-> 0)
  ** (&(''n'') # INT |-> n)
  ** (&(''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_safety_wit_3 :: "bool" where
  "arr_sum_safety_wit_3 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id566::int. (((0 <= i_id566) & (i_id566 < n)) \<longrightarrow> ((0 <= (Znth i_id566 l 0)) & ((Znth i_id566 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id567::int. (((0 <= i_id567) & (i_id567 < n)) \<longrightarrow> ((0 <= (Znth i_id567 l 0)) & ((Znth i_id567 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_safety_wit_3_split_goal_1 :: "bool" where
  "arr_sum_safety_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id568::int. (((0 <= i_id568) & (i_id568 < n)) \<longrightarrow> ((0 <= (Znth i_id568 l 0)) & ((Znth i_id568 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_safety_wit_3_split_goal_2 :: "bool" where
  "arr_sum_safety_wit_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id569::int. (((0 <= i_id569) & (i_id569 < n)) \<longrightarrow> ((0 <= (Znth i_id569 l 0)) & ((Znth i_id569 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_safety_wit_4 :: "bool" where
  "arr_sum_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id570::int. (((0 <= i_id570) & (i_id570 < n)) \<longrightarrow> ((0 <= (Znth i_id570 l 0)) & ((Znth i_id570 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_safety_wit_5 :: "bool" where
  "arr_sum_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id571::int. (((0 <= i_id571) & (i_id571 < n)) \<longrightarrow> ((0 <= (Znth i_id571 l 0)) & ((Znth i_id571 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation arr_sum_entail_wit_1 :: "bool" where
  "arr_sum_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id573::int. (((0 <= i_id573) & (i_id573 < n)) \<longrightarrow> ((0 <= (Znth i_id573 l 0)) & ((Znth i_id573 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id574::int. (((0 <= i_id574) & (i_id574 < n)) \<longrightarrow> ((0 <= (Znth i_id574 l 0)) & ((Znth i_id574 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_entail_wit_1_split_goal_1 :: "bool" where
  "arr_sum_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      (0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))))"

abbreviation arr_sum_entail_wit_2 :: "bool" where
  "arr_sum_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id576::int. (((0 <= i_id576) & (i_id576 < n)) \<longrightarrow> ((0 <= (Znth i_id576 l 0)) & ((Znth i_id576 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id577::int. (((0 <= i_id577) & (i_id577 < n)) \<longrightarrow> ((0 <= (Znth i_id577 l 0)) & ((Znth i_id577 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id578::int. (((0 <= i_id578) & (i_id578 < n)) \<longrightarrow> ((0 <= (Znth i_id578 l 0)) & ((Znth i_id578 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_entail_wit_2_split_goal_1 :: "bool" where
  "arr_sum_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id579::int. (((0 <= i_id579) & (i_id579 < n)) \<longrightarrow> ((0 <= (Znth i_id579 l 0)) & ((Znth i_id579 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))))"

abbreviation arr_sum_return_wit_1 :: "bool" where
  "arr_sum_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id580::int. (((0 <= i_id580) & (i_id580 < n)) \<longrightarrow> ((0 <= (Znth i_id580 l 0)) & ((Znth i_id580 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id581::int. (((0 <= i_id581) & (i_id581 < n)) \<longrightarrow> ((0 <= (Znth i_id581 l 0)) & ((Znth i_id581 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_return_wit_1_split_goal_1 :: "bool" where
  "arr_sum_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id582::int. (((0 <= i_id582) & (i_id582 < n)) \<longrightarrow> ((0 <= (Znth i_id582 l 0)) & ((Znth i_id582 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (ret = (sum l :: int))))"

abbreviation arr_sum_partial_solve_wit_1 :: "bool" where
  "arr_sum_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id583::int. (((0 <= i_id583) & (i_id583 < n)) \<longrightarrow> ((0 <= (Znth i_id583 l 0)) & ((Znth i_id583 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id584::int. (((0 <= i_id584) & (i_id584 < n)) \<longrightarrow> ((0 <= (Znth i_id584 l 0)) & ((Znth i_id584 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)))))"

abbreviation arr_sum_do_while_safety_wit_1 :: "bool" where
  "arr_sum_do_while_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''n'') # INT |-> n)
  ** (&(''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_2 :: "bool" where
  "arr_sum_do_while_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (&(''ret'') # INT |->_)
  ** (&(''i'') # INT |-> 0)
  ** (&(''n'') # INT |-> n)
  ** (&(''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_3 :: "bool" where
  "arr_sum_do_while_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''ret'') # INT |-> 0)
  ** (&(''i'') # INT |-> 0)
  ** (&(''n'') # INT |-> n)
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((0 + (Znth 0 l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (0 + (Znth 0 l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_4 :: "bool" where
  "arr_sum_do_while_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''ret'') # INT |-> (0 + (Znth 0 l 0)))
  ** (&(''i'') # INT |-> 0)
  ** (&(''n'') # INT |-> n)
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((0 + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (0 + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_5 :: "bool" where
  "arr_sum_do_while_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''ret'') # INT |-> (0 + (Znth 0 l 0)))
  ** (&(''i'') # INT |-> 0)
  ** (&(''n'') # INT |-> n)
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_6 :: "bool" where
  "arr_sum_do_while_safety_wit_6 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id590::int. (((0 <= i_id590) & (i_id590 < n)) \<longrightarrow> ((0 <= (Znth i_id590 l 0)) & ((Znth i_id590 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_7 :: "bool" where
  "arr_sum_do_while_safety_wit_7 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id591::int. (((0 <= i_id591) & (i_id591 < n)) \<longrightarrow> ((0 <= (Znth i_id591 l 0)) & ((Znth i_id591 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_8 :: "bool" where
  "arr_sum_do_while_safety_wit_8 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id592::int. (((0 <= i_id592) & (i_id592 < n)) \<longrightarrow> ((0 <= (Znth i_id592 l 0)) & ((Znth i_id592 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id593::int. (((0 <= i_id593) & (i_id593 < n)) \<longrightarrow> ((0 <= (Znth i_id593 l 0)) & ((Znth i_id593 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_do_while_safety_wit_8_split_goal_1 :: "bool" where
  "arr_sum_do_while_safety_wit_8_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id594::int. (((0 <= i_id594) & (i_id594 < n)) \<longrightarrow> ((0 <= (Znth i_id594 l 0)) & ((Znth i_id594 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_8_split_goal_2 :: "bool" where
  "arr_sum_do_while_safety_wit_8_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id595::int. (((0 <= i_id595) & (i_id595 < n)) \<longrightarrow> ((0 <= (Znth i_id595 l 0)) & ((Znth i_id595 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_entail_wit_1 :: "bool" where
  "arr_sum_do_while_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id596::int. (((0 <= i_id596) & (i_id596 < n)) \<longrightarrow> ((0 <= (Znth i_id596 l 0)) & ((Znth i_id596 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id597::int. (((0 <= i_id597) & (i_id597 < n)) \<longrightarrow> ((0 <= (Znth i_id597 l 0)) & ((Znth i_id597 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id598::int. (((0 <= i_id598) & (i_id598 < n)) \<longrightarrow> ((0 <= (Znth i_id598 l 0)) & ((Znth i_id598 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_do_while_entail_wit_1_split_goal_1 :: "bool" where
  "arr_sum_do_while_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id599::int. (((0 <= i_id599) & (i_id599 < n)) \<longrightarrow> ((0 <= (Znth i_id599 l 0)) & ((Znth i_id599 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))))"

abbreviation arr_sum_do_while_entail_wit_2 :: "bool" where
  "arr_sum_do_while_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= (0 + 1))\<rceil>\<^sub>p &&
  \<lceil>((0 + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id601::int. (((0 <= i_id601) & (i_id601 < n)) \<longrightarrow> ((0 <= (Znth i_id601 l 0)) & ((Znth i_id601 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>((0 + (Znth 0 l 0)) = (sum (sublist (0::int) ((0::int) + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id602::int. (((0 <= i_id602) & (i_id602 < n)) \<longrightarrow> ((0 <= (Znth i_id602 l 0)) & ((Znth i_id602 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((0 + (Znth 0 l 0)) = (sum (sublist (0::int) ((0::int) + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_do_while_entail_wit_2_split_goal_1 :: "bool" where
  "arr_sum_do_while_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((0 + (Znth 0 l 0)) = (sum (sublist (0::int) ((0::int) + 1) l :: (int list)) :: int))))"

abbreviation arr_sum_do_while_return_wit_1 :: "bool" where
  "arr_sum_do_while_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i = n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id604::int. (((0 <= i_id604) & (i_id604 < n)) \<longrightarrow> ((0 <= (Znth i_id604 l 0)) & ((Znth i_id604 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i = n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id605::int. (((0 <= i_id605) & (i_id605 < n)) \<longrightarrow> ((0 <= (Znth i_id605 l 0)) & ((Znth i_id605 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_do_while_return_wit_1_split_goal_1 :: "bool" where
  "arr_sum_do_while_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i = n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id606::int. (((0 <= i_id606) & (i_id606 < n)) \<longrightarrow> ((0 <= (Znth i_id606 l 0)) & ((Znth i_id606 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (ret = (sum l :: int))))"

abbreviation arr_sum_do_while_partial_solve_wit_1 :: "bool" where
  "arr_sum_do_while_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id608::int. (((0 <= i_id608) & (i_id608 < n)) \<longrightarrow> ((0 <= (Znth i_id608 l 0)) & ((Znth i_id608 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (0 * sizeof(INT))) # INT |-> (Znth 0 l 0))
  ** (IntArray.missing_i a (0::int) (0::int) n l)))))"

abbreviation arr_sum_do_while_partial_solve_wit_2 :: "bool" where
  "arr_sum_do_while_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id609::int. (((0 <= i_id609) & (i_id609 < n)) \<longrightarrow> ((0 <= (Znth i_id609 l 0)) & ((Znth i_id609 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i ~= n)\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id610::int. (((0 <= i_id610) & (i_id610 < n)) \<longrightarrow> ((0 <= (Znth i_id610 l 0)) & ((Znth i_id610 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)))))"

abbreviation arr_sum_for_safety_wit_1 :: "bool" where
  "arr_sum_for_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (&(''ret'') # INT |->_)
  ** (&(''i'') # INT |->_)
  ** (&(''n'') # INT |-> n)
  ** (&(''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_safety_wit_2 :: "bool" where
  "arr_sum_for_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (&(''ret'') # INT |-> 0)
  ** (&(''i'') # INT |->_)
  ** (&(''n'') # INT |-> n)
  ** (&(''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_safety_wit_3 :: "bool" where
  "arr_sum_for_safety_wit_3 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id613::int. (((0 <= i_id613) & (i_id613 < n)) \<longrightarrow> ((0 <= (Znth i_id613 l 0)) & ((Znth i_id613 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id614::int. (((0 <= i_id614) & (i_id614 < n)) \<longrightarrow> ((0 <= (Znth i_id614 l 0)) & ((Znth i_id614 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_for_safety_wit_3_split_goal_1 :: "bool" where
  "arr_sum_for_safety_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id615::int. (((0 <= i_id615) & (i_id615 < n)) \<longrightarrow> ((0 <= (Znth i_id615 l 0)) & ((Znth i_id615 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_safety_wit_3_split_goal_2 :: "bool" where
  "arr_sum_for_safety_wit_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id616::int. (((0 <= i_id616) & (i_id616 < n)) \<longrightarrow> ((0 <= (Znth i_id616 l 0)) & ((Znth i_id616 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_safety_wit_4 :: "bool" where
  "arr_sum_for_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id617::int. (((0 <= i_id617) & (i_id617 < n)) \<longrightarrow> ((0 <= (Znth i_id617 l 0)) & ((Znth i_id617 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_safety_wit_5 :: "bool" where
  "arr_sum_for_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id618::int. (((0 <= i_id618) & (i_id618 < n)) \<longrightarrow> ((0 <= (Znth i_id618 l 0)) & ((Znth i_id618 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_entail_wit_1 :: "bool" where
  "arr_sum_for_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id620::int. (((0 <= i_id620) & (i_id620 < n)) \<longrightarrow> ((0 <= (Znth i_id620 l 0)) & ((Znth i_id620 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id621::int. (((0 <= i_id621) & (i_id621 < n)) \<longrightarrow> ((0 <= (Znth i_id621 l 0)) & ((Znth i_id621 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_for_entail_wit_1_split_goal_1 :: "bool" where
  "arr_sum_for_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      (0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))))"

abbreviation arr_sum_for_entail_wit_2 :: "bool" where
  "arr_sum_for_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id623::int. (((0 <= i_id623) & (i_id623 < n)) \<longrightarrow> ((0 <= (Znth i_id623 l 0)) & ((Znth i_id623 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id624::int. (((0 <= i_id624) & (i_id624 < n)) \<longrightarrow> ((0 <= (Znth i_id624 l 0)) & ((Znth i_id624 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id625::int. (((0 <= i_id625) & (i_id625 < n)) \<longrightarrow> ((0 <= (Znth i_id625 l 0)) & ((Znth i_id625 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_for_entail_wit_2_split_goal_1 :: "bool" where
  "arr_sum_for_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id626::int. (((0 <= i_id626) & (i_id626 < n)) \<longrightarrow> ((0 <= (Znth i_id626 l 0)) & ((Znth i_id626 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))))"

abbreviation arr_sum_for_return_wit_1 :: "bool" where
  "arr_sum_for_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id627::int. (((0 <= i_id627) & (i_id627 < n)) \<longrightarrow> ((0 <= (Znth i_id627 l 0)) & ((Znth i_id627 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id628::int. (((0 <= i_id628) & (i_id628 < n)) \<longrightarrow> ((0 <= (Znth i_id628 l 0)) & ((Znth i_id628 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_for_return_wit_1_split_goal_1 :: "bool" where
  "arr_sum_for_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id629::int. (((0 <= i_id629) & (i_id629 < n)) \<longrightarrow> ((0 <= (Znth i_id629 l 0)) & ((Znth i_id629 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (ret = (sum l :: int))))"

abbreviation arr_sum_for_partial_solve_wit_1 :: "bool" where
  "arr_sum_for_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id630::int. (((0 <= i_id630) & (i_id630 < n)) \<longrightarrow> ((0 <= (Znth i_id630 l 0)) & ((Znth i_id630 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id631::int. (((0 <= i_id631) & (i_id631 < n)) \<longrightarrow> ((0 <= (Znth i_id631 l 0)) & ((Znth i_id631 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)))))"

abbreviation arr_sum_which_implies_safety_wit_1 :: "bool" where
  "arr_sum_which_implies_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (&(''ret'') # INT |->_)
  ** (&(''i'') # INT |->_)
  ** (&(''n'') # INT |-> n)
  ** (&(''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_which_implies_safety_wit_2 :: "bool" where
  "arr_sum_which_implies_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (&(''ret'') # INT |-> 0)
  ** (&(''i'') # INT |->_)
  ** (&(''n'') # INT |-> n)
  ** (&(''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_which_implies_safety_wit_3 :: "bool" where
  "arr_sum_which_implies_safety_wit_3 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id634::int. (((0 <= i_id634) & (i_id634 < n)) \<longrightarrow> ((0 <= (Znth i_id634 l 0)) & ((Znth i_id634 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id635::int. (((0 <= i_id635) & (i_id635 < n)) \<longrightarrow> ((0 <= (Znth i_id635 l 0)) & ((Znth i_id635 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_which_implies_safety_wit_3_split_goal_1 :: "bool" where
  "arr_sum_which_implies_safety_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id636::int. (((0 <= i_id636) & (i_id636 < n)) \<longrightarrow> ((0 <= (Znth i_id636 l 0)) & ((Znth i_id636 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_which_implies_safety_wit_3_split_goal_2 :: "bool" where
  "arr_sum_which_implies_safety_wit_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id637::int. (((0 <= i_id637) & (i_id637 < n)) \<longrightarrow> ((0 <= (Znth i_id637 l 0)) & ((Znth i_id637 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_which_implies_safety_wit_4 :: "bool" where
  "arr_sum_which_implies_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id638::int. (((0 <= i_id638) & (i_id638 < n)) \<longrightarrow> ((0 <= (Znth i_id638 l 0)) & ((Znth i_id638 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_which_implies_safety_wit_5 :: "bool" where
  "arr_sum_which_implies_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id639::int. (((0 <= i_id639) & (i_id639 < n)) \<longrightarrow> ((0 <= (Znth i_id639 l 0)) & ((Znth i_id639 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation arr_sum_which_implies_entail_wit_1 :: "bool" where
  "arr_sum_which_implies_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id641::int. (((0 <= i_id641) & (i_id641 < n)) \<longrightarrow> ((0 <= (Znth i_id641 l 0)) & ((Znth i_id641 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id642::int. (((0 <= i_id642) & (i_id642 < n)) \<longrightarrow> ((0 <= (Znth i_id642 l 0)) & ((Znth i_id642 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_which_implies_entail_wit_1_split_goal_1 :: "bool" where
  "arr_sum_which_implies_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      (0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))))"

abbreviation arr_sum_which_implies_entail_wit_2 :: "bool" where
  "arr_sum_which_implies_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id644::int. (((0 <= i_id644) & (i_id644 < n)) \<longrightarrow> ((0 <= (Znth i_id644 l 0)) & ((Znth i_id644 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id645::int. (((0 <= i_id645) & (i_id645 < n)) \<longrightarrow> ((0 <= (Znth i_id645 l 0)) & ((Znth i_id645 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id646::int. (((0 <= i_id646) & (i_id646 < n)) \<longrightarrow> ((0 <= (Znth i_id646 l 0)) & ((Znth i_id646 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_which_implies_entail_wit_2_split_goal_1 :: "bool" where
  "arr_sum_which_implies_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id647::int. (((0 <= i_id647) & (i_id647 < n)) \<longrightarrow> ((0 <= (Znth i_id647 l 0)) & ((Znth i_id647 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))))"

abbreviation arr_sum_which_implies_return_wit_1 :: "bool" where
  "arr_sum_which_implies_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id648::int. (((0 <= i_id648) & (i_id648 < n)) \<longrightarrow> ((0 <= (Znth i_id648 l 0)) & ((Znth i_id648 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id649::int. (((0 <= i_id649) & (i_id649 < n)) \<longrightarrow> ((0 <= (Znth i_id649 l 0)) & ((Znth i_id649 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_which_implies_return_wit_1_split_goal_1 :: "bool" where
  "arr_sum_which_implies_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id650::int. (((0 <= i_id650) & (i_id650 < n)) \<longrightarrow> ((0 <= (Znth i_id650 l 0)) & ((Znth i_id650 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (ret = (sum l :: int))))"

abbreviation arr_sum_which_implies_partial_solve_wit_1 :: "bool" where
  "arr_sum_which_implies_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id651::int. (((0 <= i_id651) & (i_id651 < n)) \<longrightarrow> ((0 <= (Znth i_id651 l 0)) & ((Znth i_id651 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id652::int. (((0 <= i_id652) & (i_id652 < n)) \<longrightarrow> ((0 <= (Znth i_id652 l 0)) & ((Znth i_id652 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)))))"

abbreviation arr_sum_update_safety_wit_1 :: "bool" where
  "arr_sum_update_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (&(''ret'') # INT |->_)
  ** (&(''i'') # INT |->_)
  ** (&(''n'') # INT |-> n)
  ** (&(''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_update_safety_wit_2 :: "bool" where
  "arr_sum_update_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (&(''ret'') # INT |-> 0)
  ** (&(''i'') # INT |->_)
  ** (&(''n'') # INT |-> n)
  ** (&(''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_update_safety_wit_3 :: "bool" where
  "arr_sum_update_safety_wit_3 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id655::int. (((0 <= i_id655) & (i_id655 < n)) \<longrightarrow> ((0 <= (Znth i_id655 l 0)) & ((Znth i_id655 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id657::int. (((i <= k_id657) & (k_id657 < n)) \<longrightarrow> ((Znth k_id657 l1 0) = (Znth k_id657 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l1 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l1 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id658::int. (((0 <= i_id658) & (i_id658 < n)) \<longrightarrow> ((0 <= (Znth i_id658 l 0)) & ((Znth i_id658 l 0) < 100)))) \<longrightarrow>
      (\<forall> k_id659::int. (((0 <= k_id659) & (k_id659 < i)) \<longrightarrow> ((Znth k_id659 l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id660::int. (((i <= k_id660) & (k_id660 < n)) \<longrightarrow> ((Znth k_id660 l1 0) = (Znth k_id660 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l1 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l1 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_update_safety_wit_3_split_goal_1 :: "bool" where
  "arr_sum_update_safety_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id661::int. (((0 <= i_id661) & (i_id661 < n)) \<longrightarrow> ((0 <= (Znth i_id661 l 0)) & ((Znth i_id661 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id663::int. (((i <= k_id663) & (k_id663 < n)) \<longrightarrow> ((Znth k_id663 l1 0) = (Znth k_id663 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l1 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_update_safety_wit_3_split_goal_2 :: "bool" where
  "arr_sum_update_safety_wit_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id664::int. (((0 <= i_id664) & (i_id664 < n)) \<longrightarrow> ((0 <= (Znth i_id664 l 0)) & ((Znth i_id664 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id666::int. (((i <= k_id666) & (k_id666 < n)) \<longrightarrow> ((Znth k_id666 l1 0) = (Znth k_id666 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l1 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_update_safety_wit_4 :: "bool" where
  "arr_sum_update_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id667::int. (((0 <= i_id667) & (i_id667 < n)) \<longrightarrow> ((0 <= (Znth i_id667 l 0)) & ((Znth i_id667 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id669::int. (((i <= k_id669) & (k_id669 < n)) \<longrightarrow> ((Znth k_id669 l1 0) = (Znth k_id669 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> (ret + (Znth i l1 0)))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_update_safety_wit_5 :: "bool" where
  "arr_sum_update_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id670::int. (((0 <= i_id670) & (i_id670 < n)) \<longrightarrow> ((0 <= (Znth i_id670 l 0)) & ((Znth i_id670 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id672::int. (((i <= k_id672) & (k_id672 < n)) \<longrightarrow> ((Znth k_id672 l1 0) = (Znth k_id672 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (0::int) l1 :: (int list)))
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> (ret + (Znth i l1 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_update_safety_wit_6 :: "bool" where
  "arr_sum_update_safety_wit_6 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id673::int. (((0 <= i_id673) & (i_id673 < n)) \<longrightarrow> ((0 <= (Znth i_id673 l 0)) & ((Znth i_id673 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id675::int. (((i <= k_id675) & (k_id675 < n)) \<longrightarrow> ((Znth k_id675 l1 0) = (Znth k_id675 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (0::int) l1 :: (int list)))
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> (ret + (Znth i l1 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation arr_sum_update_entail_wit_1 :: "bool" where
  "arr_sum_update_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  EX l1::(int list).
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id677::int. (((0 <= i_id677) & (i_id677 < n)) \<longrightarrow> ((0 <= (Znth i_id677 l 0)) & ((Znth i_id677 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k l1 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id679::int. (((0 <= k_id679) & (k_id679 < n)) \<longrightarrow> ((Znth k_id679 l1 0) = (Znth k_id679 l 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l1)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id680::int. (((0 <= i_id680) & (i_id680 < n)) \<longrightarrow> ((0 <= (Znth i_id680 l 0)) & ((Znth i_id680 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id681::int. (((0 <= k_id681) & (k_id681 < n)) \<longrightarrow> ((Znth k_id681 l 0) = (Znth k_id681 l 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id682::int. (((0 <= k_id682) & (k_id682 < 0)) \<longrightarrow> ((Znth k_id682 l 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_update_entail_wit_1_split_goal_1 :: "bool" where
  "arr_sum_update_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      (0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))))"

abbreviation arr_sum_update_entail_wit_1_split_goal_2 :: "bool" where
  "arr_sum_update_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((Znth k l 0) = (Znth k l 0))))))"

abbreviation arr_sum_update_entail_wit_1_split_goal_3 :: "bool" where
  "arr_sum_update_entail_wit_1_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k l 0) = 0)))))"

abbreviation arr_sum_update_entail_wit_1_split_goal_4 :: "bool" where
  "arr_sum_update_entail_wit_1_split_goal_4 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l))))"

abbreviation arr_sum_update_entail_wit_1_split_goal_5 :: "bool" where
  "arr_sum_update_entail_wit_1_split_goal_5 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l))))"

abbreviation arr_sum_update_entail_wit_2 :: "bool" where
  "arr_sum_update_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id690::int. (((0 <= i_id690) & (i_id690 < n)) \<longrightarrow> ((0 <= (Znth i_id690 l 0)) & ((Znth i_id690 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id692::int. (((i <= k_id692) & (k_id692 < n)) \<longrightarrow> ((Znth k_id692 l1 0) = (Znth k_id692 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (0::int) l1 :: (int list)))) |-- (  EX l1_2::(int list).
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l1_2))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id693::int. (((0 <= i_id693) & (i_id693 < n)) \<longrightarrow> ((0 <= (Znth i_id693 l 0)) & ((Znth i_id693 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id694::int. (((0 <= k_id694) & (k_id694 < (i + 1))) \<longrightarrow> ((Znth k_id694 l1_2 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id695::int. ((((i + 1) <= k_id695) & (k_id695 < n)) \<longrightarrow> ((Znth k_id695 l1_2 0) = (Znth k_id695 l 0))))\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l1 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l1_2)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id696::int. (((0 <= i_id696) & (i_id696 < n)) \<longrightarrow> ((0 <= (Znth i_id696 l 0)) & ((Znth i_id696 l 0) < 100)))) \<longrightarrow>
      (\<forall> k_id697::int. (((0 <= k_id697) & (k_id697 < i)) \<longrightarrow> ((Znth k_id697 l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id698::int. (((i <= k_id698) & (k_id698 < n)) \<longrightarrow> ((Znth k_id698 l1 0) = (Znth k_id698 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i l1 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id699::int. ((((i + 1) <= k_id699) & (k_id699 < n)) \<longrightarrow> ((Znth k_id699 (replace_Znth i (0::int) l1 :: (int list)) 0) = (Znth k_id699 l 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id700::int. (((0 <= k_id700) & (k_id700 < (i + 1))) \<longrightarrow> ((Znth k_id700 (replace_Znth i (0::int) l1 :: (int list)) 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength (replace_Znth i (0::int) l1 :: (int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_update_entail_wit_2_split_goal_1 :: "bool" where
  "arr_sum_update_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id701::int. (((0 <= i_id701) & (i_id701 < n)) \<longrightarrow> ((0 <= (Znth i_id701 l 0)) & ((Znth i_id701 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id703::int. (((i <= k_id703) & (k_id703 < n)) \<longrightarrow> ((Znth k_id703 l1 0) = (Znth k_id703 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((ret + (Znth i l1 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))))"

abbreviation arr_sum_update_entail_wit_2_split_goal_2 :: "bool" where
  "arr_sum_update_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id704::int. (((0 <= i_id704) & (i_id704 < n)) \<longrightarrow> ((0 <= (Znth i_id704 l 0)) & ((Znth i_id704 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id706::int. (((i <= k_id706) & (k_id706 < n)) \<longrightarrow> ((Znth k_id706 l1 0) = (Znth k_id706 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (\<forall> k_id707::int. ((((i + 1) <= k_id707) & (k_id707 < n)) \<longrightarrow> ((Znth k_id707 (replace_Znth i (0::int) l1 :: (int list)) 0) = (Znth k_id707 l 0))))))"

abbreviation arr_sum_update_entail_wit_2_split_goal_3 :: "bool" where
  "arr_sum_update_entail_wit_2_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (n::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id708::int. (((0 <= i_id708) & (i_id708 < n)) \<longrightarrow> ((0 <= (Znth i_id708 l 0)) & ((Znth i_id708 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id710::int. (((i <= k_id710) & (k_id710 < n)) \<longrightarrow> ((Znth k_id710 l1 0) = (Znth k_id710 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (\<forall> k_id711::int. (((0 <= k_id711) & (k_id711 < (i + 1))) \<longrightarrow> ((Znth k_id711 (replace_Znth i (0::int) l1 :: (int list)) 0) = 0)))))"

abbreviation arr_sum_update_entail_wit_2_split_goal_4 :: "bool" where
  "arr_sum_update_entail_wit_2_split_goal_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id712::int. (((0 <= i_id712) & (i_id712 < n)) \<longrightarrow> ((0 <= (Znth i_id712 l 0)) & ((Znth i_id712 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id714::int. (((i <= k_id714) & (k_id714 < n)) \<longrightarrow> ((Znth k_id714 l1 0) = (Znth k_id714 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (n = (Zlength (replace_Znth i (0::int) l1 :: (int list))))))"

abbreviation arr_sum_update_return_wit_1 :: "bool" where
  "arr_sum_update_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (l1::(int list)) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id715::int. (((0 <= i_id715) & (i_id715 < n)) \<longrightarrow> ((0 <= (Znth i_id715 l 0)) & ((Znth i_id715 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id717::int. (((i <= k_id717) & (k_id717 < n)) \<longrightarrow> ((Znth k_id717 l1 0) = (Znth k_id717 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)) |-- (  EX l1_2::(int list).
  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l1_2))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id718::int. (((0 <= i_id718) & (i_id718 < n)) \<longrightarrow> ((Znth i_id718 l1_2 0) = 0)))\<rceil>\<^sub>p
  &&  (IntArray.full a n l1_2)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (l1::(int list)) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id719::int. (((0 <= i_id719) & (i_id719 < n)) \<longrightarrow> ((0 <= (Znth i_id719 l 0)) & ((Znth i_id719 l 0) < 100)))) \<longrightarrow>
      (\<forall> k_id720::int. (((0 <= k_id720) & (k_id720 < i)) \<longrightarrow> ((Znth k_id720 l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id721::int. (((i <= k_id721) & (k_id721 < n)) \<longrightarrow> ((Znth k_id721 l1 0) = (Znth k_id721 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> i_id722::int. (((0 <= i_id722) & (i_id722 < n)) \<longrightarrow> ((Znth i_id722 l1 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_update_return_wit_1_split_goal_1 :: "bool" where
  "arr_sum_update_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (l1::(int list)) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id723::int. (((0 <= i_id723) & (i_id723 < n)) \<longrightarrow> ((0 <= (Znth i_id723 l 0)) & ((Znth i_id723 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id725::int. (((i <= k_id725) & (k_id725 < n)) \<longrightarrow> ((Znth k_id725 l1 0) = (Znth k_id725 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (\<forall> i_id726::int. (((0 <= i_id726) & (i_id726 < n)) \<longrightarrow> ((Znth i_id726 l1 0) = 0)))))"

abbreviation arr_sum_update_return_wit_1_split_goal_2 :: "bool" where
  "arr_sum_update_return_wit_1_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (l1::(int list)) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id727::int. (((0 <= i_id727) & (i_id727 < n)) \<longrightarrow> ((0 <= (Znth i_id727 l 0)) & ((Znth i_id727 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id729::int. (((i <= k_id729) & (k_id729 < n)) \<longrightarrow> ((Znth k_id729 l1 0) = (Znth k_id729 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (ret = (sum l :: int))))"

abbreviation arr_sum_update_partial_solve_wit_1 :: "bool" where
  "arr_sum_update_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id730::int. (((0 <= i_id730) & (i_id730 < n)) \<longrightarrow> ((0 <= (Znth i_id730 l 0)) & ((Znth i_id730 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id732::int. (((i <= k_id732) & (k_id732 < n)) \<longrightarrow> ((Znth k_id732 l1 0) = (Znth k_id732 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id733::int. (((0 <= i_id733) & (i_id733 < n)) \<longrightarrow> ((0 <= (Znth i_id733 l 0)) & ((Znth i_id733 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id734::int. (((0 <= k_id734) & (k_id734 < i)) \<longrightarrow> ((Znth k_id734 l1 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id735::int. (((i <= k_id735) & (k_id735 < n)) \<longrightarrow> ((Znth k_id735 l1 0) = (Znth k_id735 l 0))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i l1 0))
  ** (IntArray.missing_i a i (0::int) n l1)))))"

abbreviation arr_sum_update_partial_solve_wit_2 :: "bool" where
  "arr_sum_update_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id736::int. (((0 <= i_id736) & (i_id736 < n)) \<longrightarrow> ((0 <= (Znth i_id736 l 0)) & ((Znth i_id736 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id738::int. (((i <= k_id738) & (k_id738 < n)) \<longrightarrow> ((Znth k_id738 l1 0) = (Znth k_id738 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id739::int. (((0 <= i_id739) & (i_id739 < n)) \<longrightarrow> ((0 <= (Znth i_id739 l 0)) & ((Znth i_id739 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id740::int. (((0 <= k_id740) & (k_id740 < i)) \<longrightarrow> ((Znth k_id740 l1 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id741::int. (((i <= k_id741) & (k_id741 < n)) \<longrightarrow> ((Znth k_id741 l1 0) = (Znth k_id741 l 0))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |->_)
  ** (IntArray.missing_i a i (0::int) n l1)))))"

abbreviation arr_sum_pointer_safety_wit_1 :: "bool" where
  "arr_sum_pointer_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''n'') # INT |-> n)
  ** (&(''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_2 :: "bool" where
  "arr_sum_pointer_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (&(''ret'') # INT |->_)
  ** (&(''i'') # INT |-> 0)
  ** (&(''n'') # INT |-> n)
  ** (&(''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_3 :: "bool" where
  "arr_sum_pointer_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id744::int. (((0 <= i_id744) & (i_id744 < n)) \<longrightarrow> ((0 <= (Znth i_id744 l 0)) & ((Znth i_id744 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''endp'') # PTR |-> endp)
  ** (&(''ret'') # INT |-> ret)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_4 :: "bool" where
  "arr_sum_pointer_safety_wit_4 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * sizeof(INT)))) \<longrightarrow>
      (\<forall> i_id745::int. (((0 <= i_id745) & (i_id745 < n)) \<longrightarrow> ((0 <= (Znth i_id745 l 0)) & ((Znth i_id745 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''endp'') # PTR |-> endp)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * sizeof(INT)))) \<longrightarrow>
      (\<forall> i_id746::int. (((0 <= i_id746) & (i_id746 < n)) \<longrightarrow> ((0 <= (Znth i_id746 l 0)) & ((Znth i_id746 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''endp'') # PTR |-> endp)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_pointer_safety_wit_4_split_goal_1 :: "bool" where
  "arr_sum_pointer_safety_wit_4_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * sizeof(INT)))) \<longrightarrow>
      (\<forall> i_id747::int. (((0 <= i_id747) & (i_id747 < n)) \<longrightarrow> ((0 <= (Znth i_id747 l 0)) & ((Znth i_id747 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''endp'') # PTR |-> endp)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_4_split_goal_2 :: "bool" where
  "arr_sum_pointer_safety_wit_4_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * sizeof(INT)))) \<longrightarrow>
      (\<forall> i_id748::int. (((0 <= i_id748) & (i_id748 < n)) \<longrightarrow> ((0 <= (Znth i_id748 l 0)) & ((Znth i_id748 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''endp'') # PTR |-> endp)
  ** (&(''ret'') # INT |-> ret)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_5 :: "bool" where
  "arr_sum_pointer_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * sizeof(INT)))) \<longrightarrow>
      (\<forall> i_id749::int. (((0 <= i_id749) & (i_id749 < n)) \<longrightarrow> ((0 <= (Znth i_id749 l 0)) & ((Znth i_id749 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''endp'') # PTR |-> endp)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_6 :: "bool" where
  "arr_sum_pointer_safety_wit_6 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * sizeof(INT)))) \<longrightarrow>
      (\<forall> i_id750::int. (((0 <= i_id750) & (i_id750 < n)) \<longrightarrow> ((0 <= (Znth i_id750 l 0)) & ((Znth i_id750 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''endp'') # PTR |-> endp)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_entail_wit_1 :: "bool" where
  "arr_sum_pointer_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id752::int. (((0 <= i_id752) & (i_id752 < n)) \<longrightarrow> ((0 <= (Znth i_id752 l 0)) & ((Znth i_id752 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>((a + (n * sizeof(INT))) = (a + (n * sizeof(INT))))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id753::int. (((0 <= i_id753) & (i_id753 < n)) \<longrightarrow> ((0 <= (Znth i_id753 l 0)) & ((Znth i_id753 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_pointer_entail_wit_1_split_goal_1 :: "bool" where
  "arr_sum_pointer_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      (0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))))"

abbreviation arr_sum_pointer_entail_wit_1_split_goal_2 :: "bool" where
  "arr_sum_pointer_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l))))"

abbreviation arr_sum_pointer_entail_wit_2 :: "bool" where
  "arr_sum_pointer_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((((endp - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id756::int. (((0 <= i_id756) & (i_id756 < n)) \<longrightarrow> ((0 <= (Znth i_id756 l 0)) & ((Znth i_id756 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(endp ~= (a + (i * sizeof(INT))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id757::int. (((0 <= i_id757) & (i_id757 < n)) \<longrightarrow> ((0 <= (Znth i_id757 l 0)) & ((Znth i_id757 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(endp = (a + (n * sizeof(INT))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((((endp - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id758::int. (((0 <= i_id758) & (i_id758 < n)) \<longrightarrow> ((0 <= (Znth i_id758 l 0)) & ((Znth i_id758 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(endp ~= (a + (i * sizeof(INT))))\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_pointer_entail_wit_2_split_goal_1 :: "bool" where
  "arr_sum_pointer_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((((endp - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id759::int. (((0 <= i_id759) & (i_id759 < n)) \<longrightarrow> ((0 <= (Znth i_id759 l 0)) & ((Znth i_id759 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (endp ~= (a + (i * sizeof(INT))))))"

abbreviation arr_sum_pointer_entail_wit_2_split_goal_2 :: "bool" where
  "arr_sum_pointer_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((((endp - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id760::int. (((0 <= i_id760) & (i_id760 < n)) \<longrightarrow> ((0 <= (Znth i_id760 l 0)) & ((Znth i_id760 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (i < n)))"

abbreviation arr_sum_pointer_entail_wit_3 :: "bool" where
  "arr_sum_pointer_entail_wit_3 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * sizeof(INT)))) \<longrightarrow>
      (\<forall> i_id761::int. (((0 <= i_id761) & (i_id761 < n)) \<longrightarrow> ((0 <= (Znth i_id761 l 0)) & ((Znth i_id761 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id762::int. (((0 <= i_id762) & (i_id762 < n)) \<longrightarrow> ((0 <= (Znth i_id762 l 0)) & ((Znth i_id762 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(endp = (a + (n * sizeof(INT))))\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * sizeof(INT)))) \<longrightarrow>
      (\<forall> i_id763::int. (((0 <= i_id763) & (i_id763 < n)) \<longrightarrow> ((0 <= (Znth i_id763 l 0)) & ((Znth i_id763 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_pointer_entail_wit_3_split_goal_1 :: "bool" where
  "arr_sum_pointer_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * sizeof(INT)))) \<longrightarrow>
      (\<forall> i_id764::int. (((0 <= i_id764) & (i_id764 < n)) \<longrightarrow> ((0 <= (Znth i_id764 l 0)) & ((Znth i_id764 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))))"

abbreviation arr_sum_pointer_return_wit_1 :: "bool" where
  "arr_sum_pointer_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((((endp - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) = 0) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id765::int. (((0 <= i_id765) & (i_id765 < n)) \<longrightarrow> ((0 <= (Znth i_id765 l 0)) & ((Znth i_id765 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((((endp - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) = 0) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id766::int. (((0 <= i_id766) & (i_id766 < n)) \<longrightarrow> ((0 <= (Znth i_id766 l 0)) & ((Znth i_id766 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_pointer_return_wit_1_split_goal_1 :: "bool" where
  "arr_sum_pointer_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((((endp - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) = 0) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id767::int. (((0 <= i_id767) & (i_id767 < n)) \<longrightarrow> ((0 <= (Znth i_id767 l 0)) & ((Znth i_id767 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (ret = (sum l :: int))))"

abbreviation arr_sum_pointer_partial_solve_wit_1 :: "bool" where
  "arr_sum_pointer_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * sizeof(INT)))) \<longrightarrow>
      (\<forall> i_id768::int. (((0 <= i_id768) & (i_id768 < n)) \<longrightarrow> ((0 <= (Znth i_id768 l 0)) & ((Znth i_id768 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * sizeof(INT)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(endp ~= (a + (i * sizeof(INT))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id769::int. (((0 <= i_id769) & (i_id769 < n)) \<longrightarrow> ((0 <= (Znth i_id769 l 0)) & ((Znth i_id769 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(endp = (a + (n * sizeof(INT))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["replace_Znth", "Zlength", "IntArray.missing_i", "sublist", "ListLib.sum", "IntArray.full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + sum_goal_Operations 
+
  assumes proof_of_arr_sum_safety_wit_1: "arr_sum_safety_wit_1"
  and proof_of_arr_sum_safety_wit_2: "arr_sum_safety_wit_2"
  and proof_of_arr_sum_safety_wit_3: "arr_sum_safety_wit_3"
  and proof_of_arr_sum_safety_wit_4: "arr_sum_safety_wit_4"
  and proof_of_arr_sum_safety_wit_5: "arr_sum_safety_wit_5"
  and proof_of_arr_sum_entail_wit_1: "arr_sum_entail_wit_1"
  and proof_of_arr_sum_entail_wit_2: "arr_sum_entail_wit_2"
  and proof_of_arr_sum_return_wit_1: "arr_sum_return_wit_1"
  and proof_of_arr_sum_partial_solve_wit_1: "arr_sum_partial_solve_wit_1"
  and proof_of_arr_sum_do_while_safety_wit_1: "arr_sum_do_while_safety_wit_1"
  and proof_of_arr_sum_do_while_safety_wit_2: "arr_sum_do_while_safety_wit_2"
  and proof_of_arr_sum_do_while_safety_wit_3: "arr_sum_do_while_safety_wit_3"
  and proof_of_arr_sum_do_while_safety_wit_4: "arr_sum_do_while_safety_wit_4"
  and proof_of_arr_sum_do_while_safety_wit_5: "arr_sum_do_while_safety_wit_5"
  and proof_of_arr_sum_do_while_safety_wit_6: "arr_sum_do_while_safety_wit_6"
  and proof_of_arr_sum_do_while_safety_wit_7: "arr_sum_do_while_safety_wit_7"
  and proof_of_arr_sum_do_while_safety_wit_8: "arr_sum_do_while_safety_wit_8"
  and proof_of_arr_sum_do_while_entail_wit_1: "arr_sum_do_while_entail_wit_1"
  and proof_of_arr_sum_do_while_entail_wit_2: "arr_sum_do_while_entail_wit_2"
  and proof_of_arr_sum_do_while_return_wit_1: "arr_sum_do_while_return_wit_1"
  and proof_of_arr_sum_do_while_partial_solve_wit_1: "arr_sum_do_while_partial_solve_wit_1"
  and proof_of_arr_sum_do_while_partial_solve_wit_2: "arr_sum_do_while_partial_solve_wit_2"
  and proof_of_arr_sum_for_safety_wit_1: "arr_sum_for_safety_wit_1"
  and proof_of_arr_sum_for_safety_wit_2: "arr_sum_for_safety_wit_2"
  and proof_of_arr_sum_for_safety_wit_3: "arr_sum_for_safety_wit_3"
  and proof_of_arr_sum_for_safety_wit_4: "arr_sum_for_safety_wit_4"
  and proof_of_arr_sum_for_safety_wit_5: "arr_sum_for_safety_wit_5"
  and proof_of_arr_sum_for_entail_wit_1: "arr_sum_for_entail_wit_1"
  and proof_of_arr_sum_for_entail_wit_2: "arr_sum_for_entail_wit_2"
  and proof_of_arr_sum_for_return_wit_1: "arr_sum_for_return_wit_1"
  and proof_of_arr_sum_for_partial_solve_wit_1: "arr_sum_for_partial_solve_wit_1"
  and proof_of_arr_sum_which_implies_safety_wit_1: "arr_sum_which_implies_safety_wit_1"
  and proof_of_arr_sum_which_implies_safety_wit_2: "arr_sum_which_implies_safety_wit_2"
  and proof_of_arr_sum_which_implies_safety_wit_3: "arr_sum_which_implies_safety_wit_3"
  and proof_of_arr_sum_which_implies_safety_wit_4: "arr_sum_which_implies_safety_wit_4"
  and proof_of_arr_sum_which_implies_safety_wit_5: "arr_sum_which_implies_safety_wit_5"
  and proof_of_arr_sum_which_implies_entail_wit_1: "arr_sum_which_implies_entail_wit_1"
  and proof_of_arr_sum_which_implies_entail_wit_2: "arr_sum_which_implies_entail_wit_2"
  and proof_of_arr_sum_which_implies_return_wit_1: "arr_sum_which_implies_return_wit_1"
  and proof_of_arr_sum_which_implies_partial_solve_wit_1: "arr_sum_which_implies_partial_solve_wit_1"
  and proof_of_arr_sum_update_safety_wit_1: "arr_sum_update_safety_wit_1"
  and proof_of_arr_sum_update_safety_wit_2: "arr_sum_update_safety_wit_2"
  and proof_of_arr_sum_update_safety_wit_3: "arr_sum_update_safety_wit_3"
  and proof_of_arr_sum_update_safety_wit_4: "arr_sum_update_safety_wit_4"
  and proof_of_arr_sum_update_safety_wit_5: "arr_sum_update_safety_wit_5"
  and proof_of_arr_sum_update_safety_wit_6: "arr_sum_update_safety_wit_6"
  and proof_of_arr_sum_update_entail_wit_1: "arr_sum_update_entail_wit_1"
  and proof_of_arr_sum_update_entail_wit_2: "arr_sum_update_entail_wit_2"
  and proof_of_arr_sum_update_return_wit_1: "arr_sum_update_return_wit_1"
  and proof_of_arr_sum_update_partial_solve_wit_1: "arr_sum_update_partial_solve_wit_1"
  and proof_of_arr_sum_update_partial_solve_wit_2: "arr_sum_update_partial_solve_wit_2"
  and proof_of_arr_sum_pointer_safety_wit_1: "arr_sum_pointer_safety_wit_1"
  and proof_of_arr_sum_pointer_safety_wit_2: "arr_sum_pointer_safety_wit_2"
  and proof_of_arr_sum_pointer_safety_wit_3: "arr_sum_pointer_safety_wit_3"
  and proof_of_arr_sum_pointer_safety_wit_4: "arr_sum_pointer_safety_wit_4"
  and proof_of_arr_sum_pointer_safety_wit_5: "arr_sum_pointer_safety_wit_5"
  and proof_of_arr_sum_pointer_safety_wit_6: "arr_sum_pointer_safety_wit_6"
  and proof_of_arr_sum_pointer_entail_wit_1: "arr_sum_pointer_entail_wit_1"
  and proof_of_arr_sum_pointer_entail_wit_2: "arr_sum_pointer_entail_wit_2"
  and proof_of_arr_sum_pointer_entail_wit_3: "arr_sum_pointer_entail_wit_3"
  and proof_of_arr_sum_pointer_return_wit_1: "arr_sum_pointer_return_wit_1"
  and proof_of_arr_sum_pointer_partial_solve_wit_1: "arr_sum_pointer_partial_solve_wit_1"

end
