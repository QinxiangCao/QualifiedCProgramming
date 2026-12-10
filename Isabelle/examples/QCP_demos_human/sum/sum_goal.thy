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
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id583::int. (((0 <= i_id583) & (i_id583 < n)) \<longrightarrow> ((0 <= (Znth i_id583 l 0)) & ((Znth i_id583 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id584::int. (((0 <= i_id584) & (i_id584 < n)) \<longrightarrow> ((0 <= (Znth i_id584 l 0)) & ((Znth i_id584 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_safety_wit_3_split_goal_1 :: "bool" where
  "arr_sum_safety_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id585::int. (((0 <= i_id585) & (i_id585 < n)) \<longrightarrow> ((0 <= (Znth i_id585 l 0)) & ((Znth i_id585 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_safety_wit_3_split_goal_2 :: "bool" where
  "arr_sum_safety_wit_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id586::int. (((0 <= i_id586) & (i_id586 < n)) \<longrightarrow> ((0 <= (Znth i_id586 l 0)) & ((Znth i_id586 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_safety_wit_4 :: "bool" where
  "arr_sum_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id587::int. (((0 <= i_id587) & (i_id587 < n)) \<longrightarrow> ((0 <= (Znth i_id587 l 0)) & ((Znth i_id587 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_safety_wit_5 :: "bool" where
  "arr_sum_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id588::int. (((0 <= i_id588) & (i_id588 < n)) \<longrightarrow> ((0 <= (Znth i_id588 l 0)) & ((Znth i_id588 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation arr_sum_entail_wit_1 :: "bool" where
  "arr_sum_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id590::int. (((0 <= i_id590) & (i_id590 < n)) \<longrightarrow> ((0 <= (Znth i_id590 l 0)) & ((Znth i_id590 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id591::int. (((0 <= i_id591) & (i_id591 < n)) \<longrightarrow> ((0 <= (Znth i_id591 l 0)) & ((Znth i_id591 l 0) < 100)))) \<longrightarrow>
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
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id593::int. (((0 <= i_id593) & (i_id593 < n)) \<longrightarrow> ((0 <= (Znth i_id593 l 0)) & ((Znth i_id593 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id594::int. (((0 <= i_id594) & (i_id594 < n)) \<longrightarrow> ((0 <= (Znth i_id594 l 0)) & ((Znth i_id594 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id595::int. (((0 <= i_id595) & (i_id595 < n)) \<longrightarrow> ((0 <= (Znth i_id595 l 0)) & ((Znth i_id595 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_entail_wit_2_split_goal_1 :: "bool" where
  "arr_sum_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id596::int. (((0 <= i_id596) & (i_id596 < n)) \<longrightarrow> ((0 <= (Znth i_id596 l 0)) & ((Znth i_id596 l 0) < 100)))) \<longrightarrow>
      ((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))))"

abbreviation arr_sum_return_wit_1 :: "bool" where
  "arr_sum_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id597::int. (((0 <= i_id597) & (i_id597 < n)) \<longrightarrow> ((0 <= (Znth i_id597 l 0)) & ((Znth i_id597 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id598::int. (((0 <= i_id598) & (i_id598 < n)) \<longrightarrow> ((0 <= (Znth i_id598 l 0)) & ((Znth i_id598 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_return_wit_1_split_goal_1 :: "bool" where
  "arr_sum_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id599::int. (((0 <= i_id599) & (i_id599 < n)) \<longrightarrow> ((0 <= (Znth i_id599 l 0)) & ((Znth i_id599 l 0) < 100)))) \<longrightarrow>
      (ret = (sum l :: int))))"

abbreviation arr_sum_partial_solve_wit_1 :: "bool" where
  "arr_sum_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id600::int. (((0 <= i_id600) & (i_id600 < n)) \<longrightarrow> ((0 <= (Znth i_id600 l 0)) & ((Znth i_id600 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id601::int. (((0 <= i_id601) & (i_id601 < n)) \<longrightarrow> ((0 <= (Znth i_id601 l 0)) & ((Znth i_id601 l 0) < 100))))\<rceil>\<^sub>p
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
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id607::int. (((0 <= i_id607) & (i_id607 < n)) \<longrightarrow> ((0 <= (Znth i_id607 l 0)) & ((Znth i_id607 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_7 :: "bool" where
  "arr_sum_do_while_safety_wit_7 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id608::int. (((0 <= i_id608) & (i_id608 < n)) \<longrightarrow> ((0 <= (Znth i_id608 l 0)) & ((Znth i_id608 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_8 :: "bool" where
  "arr_sum_do_while_safety_wit_8 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id609::int. (((0 <= i_id609) & (i_id609 < n)) \<longrightarrow> ((0 <= (Znth i_id609 l 0)) & ((Znth i_id609 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id610::int. (((0 <= i_id610) & (i_id610 < n)) \<longrightarrow> ((0 <= (Znth i_id610 l 0)) & ((Znth i_id610 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_do_while_safety_wit_8_split_goal_1 :: "bool" where
  "arr_sum_do_while_safety_wit_8_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id611::int. (((0 <= i_id611) & (i_id611 < n)) \<longrightarrow> ((0 <= (Znth i_id611 l 0)) & ((Znth i_id611 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_8_split_goal_2 :: "bool" where
  "arr_sum_do_while_safety_wit_8_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id612::int. (((0 <= i_id612) & (i_id612 < n)) \<longrightarrow> ((0 <= (Znth i_id612 l 0)) & ((Znth i_id612 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_entail_wit_1 :: "bool" where
  "arr_sum_do_while_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id613::int. (((0 <= i_id613) & (i_id613 < n)) \<longrightarrow> ((0 <= (Znth i_id613 l 0)) & ((Znth i_id613 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id614::int. (((0 <= i_id614) & (i_id614 < n)) \<longrightarrow> ((0 <= (Znth i_id614 l 0)) & ((Znth i_id614 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id615::int. (((0 <= i_id615) & (i_id615 < n)) \<longrightarrow> ((0 <= (Znth i_id615 l 0)) & ((Znth i_id615 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_do_while_entail_wit_1_split_goal_1 :: "bool" where
  "arr_sum_do_while_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id616::int. (((0 <= i_id616) & (i_id616 < n)) \<longrightarrow> ((0 <= (Znth i_id616 l 0)) & ((Znth i_id616 l 0) < 100)))) \<longrightarrow>
      ((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))))"

abbreviation arr_sum_do_while_entail_wit_2 :: "bool" where
  "arr_sum_do_while_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>((0::int) <= (0 + 1))\<rceil>\<^sub>p &&
  \<lceil>((0 + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((0 + (Znth 0 l 0)) = (sum (sublist (0::int) ((0::int) + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id618::int. (((0 <= i_id618) & (i_id618 < n)) \<longrightarrow> ((0 <= (Znth i_id618 l 0)) & ((Znth i_id618 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id619::int. (((0 <= i_id619) & (i_id619 < n)) \<longrightarrow> ((0 <= (Znth i_id619 l 0)) & ((Znth i_id619 l 0) < 100)))) \<longrightarrow>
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
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id621::int. (((0 <= i_id621) & (i_id621 < n)) \<longrightarrow> ((0 <= (Znth i_id621 l 0)) & ((Znth i_id621 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id622::int. (((0 <= i_id622) & (i_id622 < n)) \<longrightarrow> ((0 <= (Znth i_id622 l 0)) & ((Znth i_id622 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_do_while_return_wit_1_split_goal_1 :: "bool" where
  "arr_sum_do_while_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i = n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id623::int. (((0 <= i_id623) & (i_id623 < n)) \<longrightarrow> ((0 <= (Znth i_id623 l 0)) & ((Znth i_id623 l 0) < 100)))) \<longrightarrow>
      (ret = (sum l :: int))))"

abbreviation arr_sum_do_while_partial_solve_wit_1 :: "bool" where
  "arr_sum_do_while_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id625::int. (((0 <= i_id625) & (i_id625 < n)) \<longrightarrow> ((0 <= (Znth i_id625 l 0)) & ((Znth i_id625 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (0 * sizeof(INT))) # INT |-> (Znth 0 l 0))
  ** (IntArray.missing_i a (0::int) (0::int) n l)))))"

abbreviation arr_sum_do_while_partial_solve_wit_2 :: "bool" where
  "arr_sum_do_while_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id626::int. (((0 <= i_id626) & (i_id626 < n)) \<longrightarrow> ((0 <= (Znth i_id626 l 0)) & ((Znth i_id626 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i ~= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id627::int. (((0 <= i_id627) & (i_id627 < n)) \<longrightarrow> ((0 <= (Znth i_id627 l 0)) & ((Znth i_id627 l 0) < 100))))\<rceil>\<^sub>p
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
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id630::int. (((0 <= i_id630) & (i_id630 < n)) \<longrightarrow> ((0 <= (Znth i_id630 l 0)) & ((Znth i_id630 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id631::int. (((0 <= i_id631) & (i_id631 < n)) \<longrightarrow> ((0 <= (Znth i_id631 l 0)) & ((Znth i_id631 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_for_safety_wit_3_split_goal_1 :: "bool" where
  "arr_sum_for_safety_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id632::int. (((0 <= i_id632) & (i_id632 < n)) \<longrightarrow> ((0 <= (Znth i_id632 l 0)) & ((Znth i_id632 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_safety_wit_3_split_goal_2 :: "bool" where
  "arr_sum_for_safety_wit_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id633::int. (((0 <= i_id633) & (i_id633 < n)) \<longrightarrow> ((0 <= (Znth i_id633 l 0)) & ((Znth i_id633 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_safety_wit_4 :: "bool" where
  "arr_sum_for_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id634::int. (((0 <= i_id634) & (i_id634 < n)) \<longrightarrow> ((0 <= (Znth i_id634 l 0)) & ((Znth i_id634 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_safety_wit_5 :: "bool" where
  "arr_sum_for_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id635::int. (((0 <= i_id635) & (i_id635 < n)) \<longrightarrow> ((0 <= (Znth i_id635 l 0)) & ((Znth i_id635 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_entail_wit_1 :: "bool" where
  "arr_sum_for_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id637::int. (((0 <= i_id637) & (i_id637 < n)) \<longrightarrow> ((0 <= (Znth i_id637 l 0)) & ((Znth i_id637 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id638::int. (((0 <= i_id638) & (i_id638 < n)) \<longrightarrow> ((0 <= (Znth i_id638 l 0)) & ((Znth i_id638 l 0) < 100)))) \<longrightarrow>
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
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id640::int. (((0 <= i_id640) & (i_id640 < n)) \<longrightarrow> ((0 <= (Znth i_id640 l 0)) & ((Znth i_id640 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id641::int. (((0 <= i_id641) & (i_id641 < n)) \<longrightarrow> ((0 <= (Znth i_id641 l 0)) & ((Znth i_id641 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id642::int. (((0 <= i_id642) & (i_id642 < n)) \<longrightarrow> ((0 <= (Znth i_id642 l 0)) & ((Znth i_id642 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_for_entail_wit_2_split_goal_1 :: "bool" where
  "arr_sum_for_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id643::int. (((0 <= i_id643) & (i_id643 < n)) \<longrightarrow> ((0 <= (Znth i_id643 l 0)) & ((Znth i_id643 l 0) < 100)))) \<longrightarrow>
      ((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))))"

abbreviation arr_sum_for_return_wit_1 :: "bool" where
  "arr_sum_for_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id644::int. (((0 <= i_id644) & (i_id644 < n)) \<longrightarrow> ((0 <= (Znth i_id644 l 0)) & ((Znth i_id644 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id645::int. (((0 <= i_id645) & (i_id645 < n)) \<longrightarrow> ((0 <= (Znth i_id645 l 0)) & ((Znth i_id645 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_for_return_wit_1_split_goal_1 :: "bool" where
  "arr_sum_for_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id646::int. (((0 <= i_id646) & (i_id646 < n)) \<longrightarrow> ((0 <= (Znth i_id646 l 0)) & ((Znth i_id646 l 0) < 100)))) \<longrightarrow>
      (ret = (sum l :: int))))"

abbreviation arr_sum_for_partial_solve_wit_1 :: "bool" where
  "arr_sum_for_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id647::int. (((0 <= i_id647) & (i_id647 < n)) \<longrightarrow> ((0 <= (Znth i_id647 l 0)) & ((Znth i_id647 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id648::int. (((0 <= i_id648) & (i_id648 < n)) \<longrightarrow> ((0 <= (Znth i_id648 l 0)) & ((Znth i_id648 l 0) < 100))))\<rceil>\<^sub>p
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
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id651::int. (((0 <= i_id651) & (i_id651 < n)) \<longrightarrow> ((0 <= (Znth i_id651 l 0)) & ((Znth i_id651 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''n'') # INT |-> n)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id652::int. (((0 <= i_id652) & (i_id652 < n)) \<longrightarrow> ((0 <= (Znth i_id652 l 0)) & ((Znth i_id652 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''n'') # INT |-> n)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_which_implies_safety_wit_3_split_goal_1 :: "bool" where
  "arr_sum_which_implies_safety_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id653::int. (((0 <= i_id653) & (i_id653 < n)) \<longrightarrow> ((0 <= (Znth i_id653 l 0)) & ((Znth i_id653 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''n'') # INT |-> n)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_which_implies_safety_wit_3_split_goal_2 :: "bool" where
  "arr_sum_which_implies_safety_wit_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id654::int. (((0 <= i_id654) & (i_id654 < n)) \<longrightarrow> ((0 <= (Znth i_id654 l 0)) & ((Znth i_id654 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''a'') # PTR |-> a)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''n'') # INT |-> n)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_which_implies_safety_wit_4 :: "bool" where
  "arr_sum_which_implies_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id655::int. (((0 <= i_id655) & (i_id655 < n)) \<longrightarrow> ((0 <= (Znth i_id655 l 0)) & ((Znth i_id655 l 0) < 100)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''a'') # PTR |-> a)
  ** (IntArray.full a n l)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))
  ** (&(''n'') # INT |-> n)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_which_implies_safety_wit_5 :: "bool" where
  "arr_sum_which_implies_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id656::int. (((0 <= i_id656) & (i_id656 < n)) \<longrightarrow> ((0 <= (Znth i_id656 l 0)) & ((Znth i_id656 l 0) < 100)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''a'') # PTR |-> a)
  ** (IntArray.full a n l)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))
  ** (&(''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation arr_sum_which_implies_entail_wit_1 :: "bool" where
  "arr_sum_which_implies_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id658::int. (((0 <= i_id658) & (i_id658 < n)) \<longrightarrow> ((0 <= (Znth i_id658 l 0)) & ((Znth i_id658 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id659::int. (((0 <= i_id659) & (i_id659 < n)) \<longrightarrow> ((0 <= (Znth i_id659 l 0)) & ((Znth i_id659 l 0) < 100)))) \<longrightarrow>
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
      ((0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id661::int. (((0 <= i_id661) & (i_id661 < n)) \<longrightarrow> ((0 <= (Znth i_id661 l 0)) & ((Znth i_id661 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id662::int. (((0 <= i_id662) & (i_id662 < n)) \<longrightarrow> ((0 <= (Znth i_id662 l 0)) & ((Znth i_id662 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id663::int. (((0 <= i_id663) & (i_id663 < n)) \<longrightarrow> ((0 <= (Znth i_id663 l 0)) & ((Znth i_id663 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_which_implies_entail_wit_2_split_goal_1 :: "bool" where
  "arr_sum_which_implies_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id664::int. (((0 <= i_id664) & (i_id664 < n)) \<longrightarrow> ((0 <= (Znth i_id664 l 0)) & ((Znth i_id664 l 0) < 100)))) \<longrightarrow>
      ((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))))"

abbreviation arr_sum_which_implies_return_wit_1 :: "bool" where
  "arr_sum_which_implies_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id665::int. (((0 <= i_id665) & (i_id665 < n)) \<longrightarrow> ((0 <= (Znth i_id665 l 0)) & ((Znth i_id665 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id666::int. (((0 <= i_id666) & (i_id666 < n)) \<longrightarrow> ((0 <= (Znth i_id666 l 0)) & ((Znth i_id666 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_which_implies_return_wit_1_split_goal_1 :: "bool" where
  "arr_sum_which_implies_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id667::int. (((0 <= i_id667) & (i_id667 < n)) \<longrightarrow> ((0 <= (Znth i_id667 l 0)) & ((Znth i_id667 l 0) < 100)))) \<longrightarrow>
      (ret = (sum l :: int))))"

abbreviation arr_sum_which_implies_partial_solve_wit_1 :: "bool" where
  "arr_sum_which_implies_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id668::int. (((0 <= i_id668) & (i_id668 < n)) \<longrightarrow> ((0 <= (Znth i_id668 l 0)) & ((Znth i_id668 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id669::int. (((0 <= i_id669) & (i_id669 < n)) \<longrightarrow> ((0 <= (Znth i_id669 l 0)) & ((Znth i_id669 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))"

abbreviation arr_sum_which_implies_partial_solve_wit_2 :: "bool" where
  "arr_sum_which_implies_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id670::int. (((0 <= i_id670) & (i_id670 < n)) \<longrightarrow> ((0 <= (Znth i_id670 l 0)) & ((Znth i_id670 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id671::int. (((0 <= i_id671) & (i_id671 < n)) \<longrightarrow> ((0 <= (Znth i_id671 l 0)) & ((Znth i_id671 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)))))"

abbreviation arr_sum_which_implies_partial_solve_wit_3 :: "bool" where
  "arr_sum_which_implies_partial_solve_wit_3 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id672::int. (((0 <= i_id672) & (i_id672 < n)) \<longrightarrow> ((0 <= (Znth i_id672 l 0)) & ((Znth i_id672 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id673::int. (((0 <= i_id673) & (i_id673 < n)) \<longrightarrow> ((0 <= (Znth i_id673 l 0)) & ((Znth i_id673 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)))))"

abbreviation arr_sum_which_implies_which_implies_wit_1 :: "bool" where
  "arr_sum_which_implies_which_implies_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (a::int).
      ((0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  ((a + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)))))"

abbreviation arr_sum_which_implies_which_implies_wit_2 :: "bool" where
  "arr_sum_which_implies_which_implies_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (i::int) (a::int).
      ((0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((  ((a + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)) |-- (  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (a::int).
      (((Znth i l 0) <= INT_MAX) \<longrightarrow>
      ((Znth i l 0) >= INT_MIN) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((  ((a + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)) |-- (  (IntArray.full a n l))))))"

abbreviation arr_sum_which_implies_which_implies_wit_2_split_goal_spatial :: "bool" where
  "arr_sum_which_implies_which_implies_wit_2_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (a::int).
      (((Znth i l 0) <= INT_MAX) \<longrightarrow>
      ((Znth i l 0) >= INT_MIN) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((  ((a + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)) |-- (  (IntArray.full a n l)))))"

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
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id676::int. (((0 <= i_id676) & (i_id676 < n)) \<longrightarrow> ((0 <= (Znth i_id676 l 0)) & ((Znth i_id676 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))
  ** (&(''a'') # PTR |-> a)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''n'') # INT |-> n)) |-- (  \<lceil>((ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id677::int. (((0 <= i_id677) & (i_id677 < n)) \<longrightarrow> ((0 <= (Znth i_id677 l 0)) & ((Znth i_id677 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))
  ** (&(''a'') # PTR |-> a)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''n'') # INT |-> n)) |-- (  \<lceil>((ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_update_safety_wit_3_split_goal_1 :: "bool" where
  "arr_sum_update_safety_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id678::int. (((0 <= i_id678) & (i_id678 < n)) \<longrightarrow> ((0 <= (Znth i_id678 l 0)) & ((Znth i_id678 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))
  ** (&(''a'') # PTR |-> a)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''n'') # INT |-> n)) |-- (  \<lceil>((ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_update_safety_wit_3_split_goal_2 :: "bool" where
  "arr_sum_update_safety_wit_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id679::int. (((0 <= i_id679) & (i_id679 < n)) \<longrightarrow> ((0 <= (Znth i_id679 l 0)) & ((Znth i_id679 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))
  ** (&(''a'') # PTR |-> a)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''n'') # INT |-> n)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_update_safety_wit_4 :: "bool" where
  "arr_sum_update_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id680::int. (((0 <= i_id680) & (i_id680 < n)) \<longrightarrow> ((0 <= (Znth i_id680 l 0)) & ((Znth i_id680 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))
  ** (&(''a'') # PTR |-> a)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> (ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)))
  ** (&(''n'') # INT |-> n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_update_safety_wit_5 :: "bool" where
  "arr_sum_update_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id681::int. (((0 <= i_id681) & (i_id681 < n)) \<longrightarrow> ((0 <= (Znth i_id681 l 0)) & ((Znth i_id681 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (0::int) (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) :: (int list)))
  ** (&(''a'') # PTR |-> a)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> (ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)))
  ** (&(''n'') # INT |-> n)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_update_safety_wit_6 :: "bool" where
  "arr_sum_update_safety_wit_6 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id682::int. (((0 <= i_id682) & (i_id682 < n)) \<longrightarrow> ((0 <= (Znth i_id682 l 0)) & ((Znth i_id682 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (0::int) (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) :: (int list)))
  ** (&(''a'') # PTR |-> a)
  ** (&(''i'') # INT |-> i)
  ** (&(''ret'') # INT |-> (ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)))
  ** (&(''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation arr_sum_update_entail_wit_1 :: "bool" where
  "arr_sum_update_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id684::int. (((0 <= i_id684) & (i_id684 < n)) \<longrightarrow> ((0 <= (Znth i_id684 l 0)) & ((Znth i_id684 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n ((zeros (0::int) :: (int list)) @ (sublist (0::int) n l :: (int list))))))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id685::int. (((0 <= i_id685) & (i_id685 < n)) \<longrightarrow> ((0 <= (Znth i_id685 l 0)) & ((Znth i_id685 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(l = ((zeros (0::int) :: (int list)) @ (sublist (0::int) n l :: (int list))))\<rceil>\<^sub>p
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
      (n = (Zlength l))))"

abbreviation arr_sum_update_entail_wit_1_split_goal_3 :: "bool" where
  "arr_sum_update_entail_wit_1_split_goal_3 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      (l = ((zeros (0::int) :: (int list)) @ (sublist (0::int) n l :: (int list))))))"

abbreviation arr_sum_update_entail_wit_2 :: "bool" where
  "arr_sum_update_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id689::int. (((0 <= i_id689) & (i_id689 < n)) \<longrightarrow> ((0 <= (Znth i_id689 l 0)) & ((Znth i_id689 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (0::int) (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) :: (int list)))) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id690::int. (((0 <= i_id690) & (i_id690 < n)) \<longrightarrow> ((0 <= (Znth i_id690 l 0)) & ((Znth i_id690 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n ((zeros (i + 1) :: (int list)) @ (sublist (i + 1) n l :: (int list))))))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id691::int. (((0 <= i_id691) & (i_id691 < n)) \<longrightarrow> ((0 <= (Znth i_id691 l 0)) & ((Znth i_id691 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>((replace_Znth i (0::int) (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) :: (int list)) = ((zeros (i + 1) :: (int list)) @ (sublist (i + 1) n l :: (int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_update_entail_wit_2_split_goal_1 :: "bool" where
  "arr_sum_update_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id692::int. (((0 <= i_id692) & (i_id692 < n)) \<longrightarrow> ((0 <= (Znth i_id692 l 0)) & ((Znth i_id692 l 0) < 100)))) \<longrightarrow>
      ((ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))))"

abbreviation arr_sum_update_entail_wit_2_split_goal_2 :: "bool" where
  "arr_sum_update_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id693::int. (((0 <= i_id693) & (i_id693 < n)) \<longrightarrow> ((0 <= (Znth i_id693 l 0)) & ((Znth i_id693 l 0) < 100)))) \<longrightarrow>
      ((replace_Znth i (0::int) (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) :: (int list)) = ((zeros (i + 1) :: (int list)) @ (sublist (i + 1) n l :: (int list))))))"

abbreviation arr_sum_update_return_wit_1 :: "bool" where
  "arr_sum_update_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id694::int. (((0 <= i_id694) & (i_id694 < n)) \<longrightarrow> ((0 <= (Znth i_id694 l 0)) & ((Znth i_id694 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n ((zeros i :: (int list)) @ (sublist i n l :: (int list))))) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n (zeros n :: (int list)))))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id695::int. (((0 <= i_id695) & (i_id695 < n)) \<longrightarrow> ((0 <= (Znth i_id695 l 0)) & ((Znth i_id695 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p &&
  \<lceil>(((zeros i :: (int list)) @ (sublist i n l :: (int list))) = (zeros n :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_update_return_wit_1_split_goal_1 :: "bool" where
  "arr_sum_update_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id696::int. (((0 <= i_id696) & (i_id696 < n)) \<longrightarrow> ((0 <= (Znth i_id696 l 0)) & ((Znth i_id696 l 0) < 100)))) \<longrightarrow>
      (ret = (sum l :: int))))"

abbreviation arr_sum_update_return_wit_1_split_goal_2 :: "bool" where
  "arr_sum_update_return_wit_1_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id697::int. (((0 <= i_id697) & (i_id697 < n)) \<longrightarrow> ((0 <= (Znth i_id697 l 0)) & ((Znth i_id697 l 0) < 100)))) \<longrightarrow>
      (((zeros i :: (int list)) @ (sublist i n l :: (int list))) = (zeros n :: (int list)))))"

abbreviation arr_sum_update_partial_solve_wit_1 :: "bool" where
  "arr_sum_update_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id698::int. (((0 <= i_id698) & (i_id698 < n)) \<longrightarrow> ((0 <= (Znth i_id698 l 0)) & ((Znth i_id698 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n ((zeros i :: (int list)) @ (sublist i n l :: (int list))))) |-- (  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id699::int. (((0 <= i_id699) & (i_id699 < n)) \<longrightarrow> ((0 <= (Znth i_id699 l 0)) & ((Znth i_id699 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n ((zeros i :: (int list)) @ (sublist i n l :: (int list))))))))"

abbreviation arr_sum_update_partial_solve_wit_2 :: "bool" where
  "arr_sum_update_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id700::int. (((0 <= i_id700) & (i_id700 < n)) \<longrightarrow> ((0 <= (Znth i_id700 l 0)) & ((Znth i_id700 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id701::int. (((0 <= i_id701) & (i_id701 < n)) \<longrightarrow> ((0 <= (Znth i_id701 l 0)) & ((Znth i_id701 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0))
  ** (IntArray.missing_i a i (0::int) n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))))))"

abbreviation arr_sum_update_partial_solve_wit_3 :: "bool" where
  "arr_sum_update_partial_solve_wit_3 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id702::int. (((0 <= i_id702) & (i_id702 < n)) \<longrightarrow> ((0 <= (Znth i_id702 l 0)) & ((Znth i_id702 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id703::int. (((0 <= i_id703) & (i_id703 < n)) \<longrightarrow> ((0 <= (Znth i_id703 l 0)) & ((Znth i_id703 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |->_)
  ** (IntArray.missing_i a i (0::int) n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))))))"

abbreviation arr_sum_update_which_implies_wit_1 :: "bool" where
  "arr_sum_update_which_implies_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int).
      ((0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      ((  (IntArray.full a n ((zeros i :: (int list)) @ (sublist i n l :: (int list))))) |-- (  (IntArray.missing_i a i (0::int) n ((zeros i :: (int list)) @ (sublist i n l :: (int list))))
  ** ((a + (i * sizeof(INT))) # INT |-> (Znth i l 0))))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int).
      ((0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((Znth i l 0) = (Znth i ((zeros i :: (int list)) @ (sublist i n l :: (int list))) 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_update_which_implies_wit_1_split_goal_1 :: "bool" where
  "arr_sum_update_which_implies_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int).
      ((0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      ((Znth i l 0) = (Znth i ((zeros i :: (int list)) @ (sublist i n l :: (int list))) 0))))"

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
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id706::int. (((0 <= i_id706) & (i_id706 < n)) \<longrightarrow> ((0 <= (Znth i_id706 l 0)) & ((Znth i_id706 l 0) < 100)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''endp'') # PTR |-> (a + (n * sizeof(INT))))
  ** (&(''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_4 :: "bool" where
  "arr_sum_pointer_safety_wit_4 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id707::int. (((0 <= i_id707) & (i_id707 < n)) \<longrightarrow> ((0 <= (Znth i_id707 l 0)) & ((Znth i_id707 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''endp'') # PTR |-> (a + (n * sizeof(INT))))
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id708::int. (((0 <= i_id708) & (i_id708 < n)) \<longrightarrow> ((0 <= (Znth i_id708 l 0)) & ((Znth i_id708 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''endp'') # PTR |-> (a + (n * sizeof(INT))))
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_pointer_safety_wit_4_split_goal_1 :: "bool" where
  "arr_sum_pointer_safety_wit_4_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id709::int. (((0 <= i_id709) & (i_id709 < n)) \<longrightarrow> ((0 <= (Znth i_id709 l 0)) & ((Znth i_id709 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''endp'') # PTR |-> (a + (n * sizeof(INT))))
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_4_split_goal_2 :: "bool" where
  "arr_sum_pointer_safety_wit_4_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id710::int. (((0 <= i_id710) & (i_id710 < n)) \<longrightarrow> ((0 <= (Znth i_id710 l 0)) & ((Znth i_id710 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> ret)
  ** (&(''endp'') # PTR |-> (a + (n * sizeof(INT))))
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_5 :: "bool" where
  "arr_sum_pointer_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id711::int. (((0 <= i_id711) & (i_id711 < n)) \<longrightarrow> ((0 <= (Znth i_id711 l 0)) & ((Znth i_id711 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))
  ** (&(''endp'') # PTR |-> (a + (n * sizeof(INT))))
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_6 :: "bool" where
  "arr_sum_pointer_safety_wit_6 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id712::int. (((0 <= i_id712) & (i_id712 < n)) \<longrightarrow> ((0 <= (Znth i_id712 l 0)) & ((Znth i_id712 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** (&(''i'') # INT |-> i)
  ** (&(''n'') # INT |-> n)
  ** (&(''ret'') # INT |-> (ret + (Znth i l 0)))
  ** (&(''endp'') # PTR |-> (a + (n * sizeof(INT))))
  ** (&(''a'') # PTR |-> a)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_entail_wit_1 :: "bool" where
  "arr_sum_pointer_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id714::int. (((0 <= i_id714) & (i_id714 < n)) \<longrightarrow> ((0 <= (Znth i_id714 l 0)) & ((Znth i_id714 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id715::int. (((0 <= i_id715) & (i_id715 < n)) \<longrightarrow> ((0 <= (Znth i_id715 l 0)) & ((Znth i_id715 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_pointer_entail_wit_1_split_goal_1 :: "bool" where
  "arr_sum_pointer_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      (0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))))"

abbreviation arr_sum_pointer_entail_wit_2 :: "bool" where
  "arr_sum_pointer_entail_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      (((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id717::int. (((0 <= i_id717) & (i_id717 < n)) \<longrightarrow> ((0 <= (Znth i_id717 l 0)) & ((Znth i_id717 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i ~= n)\<rceil>\<^sub>p &&
  \<lceil>((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id718::int. (((0 <= i_id718) & (i_id718 < n)) \<longrightarrow> ((0 <= (Znth i_id718 l 0)) & ((Znth i_id718 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      (((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id719::int. (((0 <= i_id719) & (i_id719 < n)) \<longrightarrow> ((0 <= (Znth i_id719 l 0)) & ((Znth i_id719 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(i ~= n)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_pointer_entail_wit_2_split_goal_1 :: "bool" where
  "arr_sum_pointer_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      (((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id720::int. (((0 <= i_id720) & (i_id720 < n)) \<longrightarrow> ((0 <= (Znth i_id720 l 0)) & ((Znth i_id720 l 0) < 100)))) \<longrightarrow>
      (i ~= n)))"

abbreviation arr_sum_pointer_entail_wit_3 :: "bool" where
  "arr_sum_pointer_entail_wit_3 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id721::int. (((0 <= i_id721) & (i_id721 < n)) \<longrightarrow> ((0 <= (Znth i_id721 l 0)) & ((Znth i_id721 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id722::int. (((0 <= i_id722) & (i_id722 < n)) \<longrightarrow> ((0 <= (Znth i_id722 l 0)) & ((Znth i_id722 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id723::int. (((0 <= i_id723) & (i_id723 < n)) \<longrightarrow> ((0 <= (Znth i_id723 l 0)) & ((Znth i_id723 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_pointer_entail_wit_3_split_goal_1 :: "bool" where
  "arr_sum_pointer_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id724::int. (((0 <= i_id724) & (i_id724 < n)) \<longrightarrow> ((0 <= (Znth i_id724 l 0)) & ((Znth i_id724 l 0) < 100)))) \<longrightarrow>
      ((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))))"

abbreviation arr_sum_pointer_return_wit_1 :: "bool" where
  "arr_sum_pointer_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      (((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id725::int. (((0 <= i_id725) & (i_id725 < n)) \<longrightarrow> ((0 <= (Znth i_id725 l 0)) & ((Znth i_id725 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      (((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id726::int. (((0 <= i_id726) & (i_id726 < n)) \<longrightarrow> ((0 <= (Znth i_id726 l 0)) & ((Znth i_id726 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_pointer_return_wit_1_split_goal_1 :: "bool" where
  "arr_sum_pointer_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      (((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id727::int. (((0 <= i_id727) & (i_id727 < n)) \<longrightarrow> ((0 <= (Znth i_id727 l 0)) & ((Znth i_id727 l 0) < 100)))) \<longrightarrow>
      (ret = (sum l :: int))))"

abbreviation arr_sum_pointer_partial_solve_wit_1 :: "bool" where
  "arr_sum_pointer_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id728::int. (((0 <= i_id728) & (i_id728 < n)) \<longrightarrow> ((0 <= (Znth i_id728 l 0)) & ((Znth i_id728 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i ~= n)\<rceil>\<^sub>p &&
  \<lceil>((((a + (n * sizeof(INT))) - (a + (i * sizeof(INT)))) \<div> sizeof(INT)) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id729::int. (((0 <= i_id729) & (i_id729 < n)) \<longrightarrow> ((0 <= (Znth i_id729 l 0)) & ((Znth i_id729 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["zeros", "replace_Znth", "Zlength", "INT_MIN", "INT_MAX", "IntArray.missing_i", "sublist", "ListLib.sum", "IntArray.full"]\<close>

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
  and proof_of_arr_sum_which_implies_partial_solve_wit_2: "arr_sum_which_implies_partial_solve_wit_2"
  and proof_of_arr_sum_which_implies_partial_solve_wit_3: "arr_sum_which_implies_partial_solve_wit_3"
  and proof_of_arr_sum_which_implies_which_implies_wit_1: "arr_sum_which_implies_which_implies_wit_1"
  and proof_of_arr_sum_which_implies_which_implies_wit_2: "arr_sum_which_implies_which_implies_wit_2"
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
  and proof_of_arr_sum_update_partial_solve_wit_3: "arr_sum_update_partial_solve_wit_3"
  and proof_of_arr_sum_update_which_implies_wit_1: "arr_sum_update_which_implies_wit_1"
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
