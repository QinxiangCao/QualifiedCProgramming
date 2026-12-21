theory sum_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "AUXLib.ListLib"
begin

named_theorems sum_goal_vc_proofs "Primary VC proofs"

locale sum_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

local_setup \<open>Printer_External_Syntax.bind [("sum", "ListLib.sum")]\<close>

abbreviation arr_sum_safety_wit_1 :: "bool" where
  "arr_sum_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_safety_wit_2 :: "bool" where
  "arr_sum_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''ret'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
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
      (\<forall> i_id637::int. (((0 <= i_id637) & (i_id637 < n)) \<longrightarrow> ((0 <= (Znth i_id637 l 0)) & ((Znth i_id637 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id638::int. (((0 <= i_id638) & (i_id638 < n)) \<longrightarrow> ((0 <= (Znth i_id638 l 0)) & ((Znth i_id638 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id639::int. (((0 <= i_id639) & (i_id639 < n)) \<longrightarrow> ((0 <= (Znth i_id639 l 0)) & ((Znth i_id639 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_safety_wit_3_split_goal_2 :: "bool" where
  "arr_sum_safety_wit_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id640::int. (((0 <= i_id640) & (i_id640 < n)) \<longrightarrow> ((0 <= (Znth i_id640 l 0)) & ((Znth i_id640 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_safety_wit_4 :: "bool" where
  "arr_sum_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id641::int. (((0 <= i_id641) & (i_id641 < n)) \<longrightarrow> ((0 <= (Znth i_id641 l 0)) & ((Znth i_id641 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id642::int. (((0 <= i_id642) & (i_id642 < n)) \<longrightarrow> ((0 <= (Znth i_id642 l 0)) & ((Znth i_id642 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> i_id644::int. (((0 <= i_id644) & (i_id644 < n)) \<longrightarrow> ((0 <= (Znth i_id644 l 0)) & ((Znth i_id644 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id645::int. (((0 <= i_id645) & (i_id645 < n)) \<longrightarrow> ((0 <= (Znth i_id645 l 0)) & ((Znth i_id645 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id647::int. (((0 <= i_id647) & (i_id647 < n)) \<longrightarrow> ((0 <= (Znth i_id647 l 0)) & ((Znth i_id647 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id648::int. (((0 <= i_id648) & (i_id648 < n)) \<longrightarrow> ((0 <= (Znth i_id648 l 0)) & ((Znth i_id648 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id649::int. (((0 <= i_id649) & (i_id649 < n)) \<longrightarrow> ((0 <= (Znth i_id649 l 0)) & ((Znth i_id649 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id650::int. (((0 <= i_id650) & (i_id650 < n)) \<longrightarrow> ((0 <= (Znth i_id650 l 0)) & ((Znth i_id650 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id651::int. (((0 <= i_id651) & (i_id651 < n)) \<longrightarrow> ((0 <= (Znth i_id651 l 0)) & ((Znth i_id651 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id652::int. (((0 <= i_id652) & (i_id652 < n)) \<longrightarrow> ((0 <= (Znth i_id652 l 0)) & ((Znth i_id652 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id653::int. (((0 <= i_id653) & (i_id653 < n)) \<longrightarrow> ((0 <= (Znth i_id653 l 0)) & ((Znth i_id653 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id654::int. (((0 <= i_id654) & (i_id654 < n)) \<longrightarrow> ((0 <= (Znth i_id654 l 0)) & ((Znth i_id654 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id655::int. (((0 <= i_id655) & (i_id655 < n)) \<longrightarrow> ((0 <= (Znth i_id655 l 0)) & ((Znth i_id655 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)))))"

abbreviation arr_sum_do_while_safety_wit_1 :: "bool" where
  "arr_sum_do_while_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_2 :: "bool" where
  "arr_sum_do_while_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''ret'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_3 :: "bool" where
  "arr_sum_do_while_safety_wit_3 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((0 + (Znth 0 l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (0 + (Znth 0 l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_4 :: "bool" where
  "arr_sum_do_while_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (0 + (Znth 0 l 0)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((0 + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (0 + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_5 :: "bool" where
  "arr_sum_do_while_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (0 + (Znth 0 l 0)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id661::int. (((0 <= i_id661) & (i_id661 < n)) \<longrightarrow> ((0 <= (Znth i_id661 l 0)) & ((Znth i_id661 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id662::int. (((0 <= i_id662) & (i_id662 < n)) \<longrightarrow> ((0 <= (Znth i_id662 l 0)) & ((Znth i_id662 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id663::int. (((0 <= i_id663) & (i_id663 < n)) \<longrightarrow> ((0 <= (Znth i_id663 l 0)) & ((Znth i_id663 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id664::int. (((0 <= i_id664) & (i_id664 < n)) \<longrightarrow> ((0 <= (Znth i_id664 l 0)) & ((Znth i_id664 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id665::int. (((0 <= i_id665) & (i_id665 < n)) \<longrightarrow> ((0 <= (Znth i_id665 l 0)) & ((Znth i_id665 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_8_split_goal_2 :: "bool" where
  "arr_sum_do_while_safety_wit_8_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id666::int. (((0 <= i_id666) & (i_id666 < n)) \<longrightarrow> ((0 <= (Znth i_id666 l 0)) & ((Znth i_id666 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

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
      (\<forall> i_id667::int. (((0 <= i_id667) & (i_id667 < n)) \<longrightarrow> ((0 <= (Znth i_id667 l 0)) & ((Znth i_id667 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id668::int. (((0 <= i_id668) & (i_id668 < n)) \<longrightarrow> ((0 <= (Znth i_id668 l 0)) & ((Znth i_id668 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id669::int. (((0 <= i_id669) & (i_id669 < n)) \<longrightarrow> ((0 <= (Znth i_id669 l 0)) & ((Znth i_id669 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id670::int. (((0 <= i_id670) & (i_id670 < n)) \<longrightarrow> ((0 <= (Znth i_id670 l 0)) & ((Znth i_id670 l 0) < 100)))) \<longrightarrow>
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
  \<lceil>(\<forall> i_id672::int. (((0 <= i_id672) & (i_id672 < n)) \<longrightarrow> ((0 <= (Znth i_id672 l 0)) & ((Znth i_id672 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id673::int. (((0 <= i_id673) & (i_id673 < n)) \<longrightarrow> ((0 <= (Znth i_id673 l 0)) & ((Znth i_id673 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id675::int. (((0 <= i_id675) & (i_id675 < n)) \<longrightarrow> ((0 <= (Znth i_id675 l 0)) & ((Znth i_id675 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id676::int. (((0 <= i_id676) & (i_id676 < n)) \<longrightarrow> ((0 <= (Znth i_id676 l 0)) & ((Znth i_id676 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id677::int. (((0 <= i_id677) & (i_id677 < n)) \<longrightarrow> ((0 <= (Znth i_id677 l 0)) & ((Znth i_id677 l 0) < 100)))) \<longrightarrow>
      (ret = (sum l :: int))))"

abbreviation arr_sum_do_while_partial_solve_wit_1 :: "bool" where
  "arr_sum_do_while_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id679::int. (((0 <= i_id679) & (i_id679 < n)) \<longrightarrow> ((0 <= (Znth i_id679 l 0)) & ((Znth i_id679 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 0 l 0))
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
      (\<forall> i_id680::int. (((0 <= i_id680) & (i_id680 < n)) \<longrightarrow> ((0 <= (Znth i_id680 l 0)) & ((Znth i_id680 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i ~= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id681::int. (((0 <= i_id681) & (i_id681 < n)) \<longrightarrow> ((0 <= (Znth i_id681 l 0)) & ((Znth i_id681 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)))))"

abbreviation arr_sum_for_safety_wit_1 :: "bool" where
  "arr_sum_for_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''ret'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_safety_wit_2 :: "bool" where
  "arr_sum_for_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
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
      (\<forall> i_id684::int. (((0 <= i_id684) & (i_id684 < n)) \<longrightarrow> ((0 <= (Znth i_id684 l 0)) & ((Znth i_id684 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id685::int. (((0 <= i_id685) & (i_id685 < n)) \<longrightarrow> ((0 <= (Znth i_id685 l 0)) & ((Znth i_id685 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id686::int. (((0 <= i_id686) & (i_id686 < n)) \<longrightarrow> ((0 <= (Znth i_id686 l 0)) & ((Znth i_id686 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_safety_wit_3_split_goal_2 :: "bool" where
  "arr_sum_for_safety_wit_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id687::int. (((0 <= i_id687) & (i_id687 < n)) \<longrightarrow> ((0 <= (Znth i_id687 l 0)) & ((Znth i_id687 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_safety_wit_4 :: "bool" where
  "arr_sum_for_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id688::int. (((0 <= i_id688) & (i_id688 < n)) \<longrightarrow> ((0 <= (Znth i_id688 l 0)) & ((Znth i_id688 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id689::int. (((0 <= i_id689) & (i_id689 < n)) \<longrightarrow> ((0 <= (Znth i_id689 l 0)) & ((Znth i_id689 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> i_id691::int. (((0 <= i_id691) & (i_id691 < n)) \<longrightarrow> ((0 <= (Znth i_id691 l 0)) & ((Znth i_id691 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id692::int. (((0 <= i_id692) & (i_id692 < n)) \<longrightarrow> ((0 <= (Znth i_id692 l 0)) & ((Znth i_id692 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id694::int. (((0 <= i_id694) & (i_id694 < n)) \<longrightarrow> ((0 <= (Znth i_id694 l 0)) & ((Znth i_id694 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id695::int. (((0 <= i_id695) & (i_id695 < n)) \<longrightarrow> ((0 <= (Znth i_id695 l 0)) & ((Znth i_id695 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id696::int. (((0 <= i_id696) & (i_id696 < n)) \<longrightarrow> ((0 <= (Znth i_id696 l 0)) & ((Znth i_id696 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id697::int. (((0 <= i_id697) & (i_id697 < n)) \<longrightarrow> ((0 <= (Znth i_id697 l 0)) & ((Znth i_id697 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id698::int. (((0 <= i_id698) & (i_id698 < n)) \<longrightarrow> ((0 <= (Znth i_id698 l 0)) & ((Znth i_id698 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id699::int. (((0 <= i_id699) & (i_id699 < n)) \<longrightarrow> ((0 <= (Znth i_id699 l 0)) & ((Znth i_id699 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id700::int. (((0 <= i_id700) & (i_id700 < n)) \<longrightarrow> ((0 <= (Znth i_id700 l 0)) & ((Znth i_id700 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id701::int. (((0 <= i_id701) & (i_id701 < n)) \<longrightarrow> ((0 <= (Znth i_id701 l 0)) & ((Znth i_id701 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id702::int. (((0 <= i_id702) & (i_id702 < n)) \<longrightarrow> ((0 <= (Znth i_id702 l 0)) & ((Znth i_id702 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)))))"

abbreviation arr_sum_which_implies_safety_wit_1 :: "bool" where
  "arr_sum_which_implies_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''ret'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_which_implies_safety_wit_2 :: "bool" where
  "arr_sum_which_implies_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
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
      (\<forall> i_id705::int. (((0 <= i_id705) & (i_id705 < n)) \<longrightarrow> ((0 <= (Znth i_id705 l 0)) & ((Znth i_id705 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id706::int. (((0 <= i_id706) & (i_id706 < n)) \<longrightarrow> ((0 <= (Znth i_id706 l 0)) & ((Znth i_id706 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id707::int. (((0 <= i_id707) & (i_id707 < n)) \<longrightarrow> ((0 <= (Znth i_id707 l 0)) & ((Znth i_id707 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_which_implies_safety_wit_3_split_goal_2 :: "bool" where
  "arr_sum_which_implies_safety_wit_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id708::int. (((0 <= i_id708) & (i_id708 < n)) \<longrightarrow> ((0 <= (Znth i_id708 l 0)) & ((Znth i_id708 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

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
      (\<forall> i_id709::int. (((0 <= i_id709) & (i_id709 < n)) \<longrightarrow> ((0 <= (Znth i_id709 l 0)) & ((Znth i_id709 l 0) < 100)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id710::int. (((0 <= i_id710) & (i_id710 < n)) \<longrightarrow> ((0 <= (Znth i_id710 l 0)) & ((Znth i_id710 l 0) < 100)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> i_id712::int. (((0 <= i_id712) & (i_id712 < n)) \<longrightarrow> ((0 <= (Znth i_id712 l 0)) & ((Znth i_id712 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id713::int. (((0 <= i_id713) & (i_id713 < n)) \<longrightarrow> ((0 <= (Znth i_id713 l 0)) & ((Znth i_id713 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id715::int. (((0 <= i_id715) & (i_id715 < n)) \<longrightarrow> ((0 <= (Znth i_id715 l 0)) & ((Znth i_id715 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id716::int. (((0 <= i_id716) & (i_id716 < n)) \<longrightarrow> ((0 <= (Znth i_id716 l 0)) & ((Znth i_id716 l 0) < 100))))\<rceil>\<^sub>p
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
      (\<forall> i_id717::int. (((0 <= i_id717) & (i_id717 < n)) \<longrightarrow> ((0 <= (Znth i_id717 l 0)) & ((Znth i_id717 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id718::int. (((0 <= i_id718) & (i_id718 < n)) \<longrightarrow> ((0 <= (Znth i_id718 l 0)) & ((Znth i_id718 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id719::int. (((0 <= i_id719) & (i_id719 < n)) \<longrightarrow> ((0 <= (Znth i_id719 l 0)) & ((Znth i_id719 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id720::int. (((0 <= i_id720) & (i_id720 < n)) \<longrightarrow> ((0 <= (Znth i_id720 l 0)) & ((Znth i_id720 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id721::int. (((0 <= i_id721) & (i_id721 < n)) \<longrightarrow> ((0 <= (Znth i_id721 l 0)) & ((Znth i_id721 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id722::int. (((0 <= i_id722) & (i_id722 < n)) \<longrightarrow> ((0 <= (Znth i_id722 l 0)) & ((Znth i_id722 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id723::int. (((0 <= i_id723) & (i_id723 < n)) \<longrightarrow> ((0 <= (Znth i_id723 l 0)) & ((Znth i_id723 l 0) < 100))))\<rceil>\<^sub>p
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
      (\<forall> i_id724::int. (((0 <= i_id724) & (i_id724 < n)) \<longrightarrow> ((0 <= (Znth i_id724 l 0)) & ((Znth i_id724 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id725::int. (((0 <= i_id725) & (i_id725 < n)) \<longrightarrow> ((0 <= (Znth i_id725 l 0)) & ((Znth i_id725 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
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
      (\<forall> i_id726::int. (((0 <= i_id726) & (i_id726 < n)) \<longrightarrow> ((0 <= (Znth i_id726 l 0)) & ((Znth i_id726 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id727::int. (((0 <= i_id727) & (i_id727 < n)) \<longrightarrow> ((0 <= (Znth i_id727 l 0)) & ((Znth i_id727 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)))))"

abbreviation arr_sum_which_implies_which_implies_wit_1 :: "bool" where
  "arr_sum_which_implies_which_implies_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (a::int).
      ((0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)))))"

abbreviation arr_sum_which_implies_which_implies_wit_2 :: "bool" where
  "arr_sum_which_implies_which_implies_wit_2 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (i::int) (a::int).
      ((0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)) |-- (  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (a::int).
      (((Znth i l 0) <= INT_MAX) \<longrightarrow>
      ((Znth i l 0) >= INT_MIN) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)) |-- (  (IntArray.full a n l))))))"

abbreviation arr_sum_which_implies_which_implies_wit_2_split_goal_spatial :: "bool" where
  "arr_sum_which_implies_which_implies_wit_2_split_goal_spatial \<equiv>
    (\<forall> (l::(int list)) (n::int) (i::int) (a::int).
      (((Znth i l 0) <= INT_MAX) \<longrightarrow>
      ((Znth i l 0) >= INT_MIN) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)) |-- (  (IntArray.full a n l)))))"

abbreviation arr_sum_update_safety_wit_1 :: "bool" where
  "arr_sum_update_safety_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''ret'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_update_safety_wit_2 :: "bool" where
  "arr_sum_update_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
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
      (\<forall> i_id730::int. (((0 <= i_id730) & (i_id730 < n)) \<longrightarrow> ((0 <= (Znth i_id730 l 0)) & ((Znth i_id730 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id731::int. (((0 <= i_id731) & (i_id731 < n)) \<longrightarrow> ((0 <= (Znth i_id731 l 0)) & ((Znth i_id731 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id732::int. (((0 <= i_id732) & (i_id732 < n)) \<longrightarrow> ((0 <= (Znth i_id732 l 0)) & ((Znth i_id732 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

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
      (\<forall> i_id733::int. (((0 <= i_id733) & (i_id733 < n)) \<longrightarrow> ((0 <= (Znth i_id733 l 0)) & ((Znth i_id733 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)))\<rceil>\<^sub>p))))"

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
      (\<forall> i_id734::int. (((0 <= i_id734) & (i_id734 < n)) \<longrightarrow> ((0 <= (Znth i_id734 l 0)) & ((Znth i_id734 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id735::int. (((0 <= i_id735) & (i_id735 < n)) \<longrightarrow> ((0 <= (Znth i_id735 l 0)) & ((Znth i_id735 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (0::int) (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id736::int. (((0 <= i_id736) & (i_id736 < n)) \<longrightarrow> ((0 <= (Znth i_id736 l 0)) & ((Znth i_id736 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (0::int) (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> i_id738::int. (((0 <= i_id738) & (i_id738 < n)) \<longrightarrow> ((0 <= (Znth i_id738 l 0)) & ((Znth i_id738 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n ((zeros (0::int) :: (int list)) @ (sublist (0::int) n l :: (int list))))))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id739::int. (((0 <= i_id739) & (i_id739 < n)) \<longrightarrow> ((0 <= (Znth i_id739 l 0)) & ((Znth i_id739 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id743::int. (((0 <= i_id743) & (i_id743 < n)) \<longrightarrow> ((0 <= (Znth i_id743 l 0)) & ((Znth i_id743 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (0::int) (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) :: (int list)))) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id744::int. (((0 <= i_id744) & (i_id744 < n)) \<longrightarrow> ((0 <= (Znth i_id744 l 0)) & ((Znth i_id744 l 0) < 100))))\<rceil>\<^sub>p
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
      (\<forall> i_id745::int. (((0 <= i_id745) & (i_id745 < n)) \<longrightarrow> ((0 <= (Znth i_id745 l 0)) & ((Znth i_id745 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id746::int. (((0 <= i_id746) & (i_id746 < n)) \<longrightarrow> ((0 <= (Znth i_id746 l 0)) & ((Znth i_id746 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id747::int. (((0 <= i_id747) & (i_id747 < n)) \<longrightarrow> ((0 <= (Znth i_id747 l 0)) & ((Znth i_id747 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id748::int. (((0 <= i_id748) & (i_id748 < n)) \<longrightarrow> ((0 <= (Znth i_id748 l 0)) & ((Znth i_id748 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id749::int. (((0 <= i_id749) & (i_id749 < n)) \<longrightarrow> ((0 <= (Znth i_id749 l 0)) & ((Znth i_id749 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id750::int. (((0 <= i_id750) & (i_id750 < n)) \<longrightarrow> ((0 <= (Znth i_id750 l 0)) & ((Znth i_id750 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id751::int. (((0 <= i_id751) & (i_id751 < n)) \<longrightarrow> ((0 <= (Znth i_id751 l 0)) & ((Znth i_id751 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id752::int. (((0 <= i_id752) & (i_id752 < n)) \<longrightarrow> ((0 <= (Znth i_id752 l 0)) & ((Znth i_id752 l 0) < 100)))) \<longrightarrow>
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
  \<lceil>(\<forall> i_id753::int. (((0 <= i_id753) & (i_id753 < n)) \<longrightarrow> ((0 <= (Znth i_id753 l 0)) & ((Znth i_id753 l 0) < 100))))\<rceil>\<^sub>p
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
      (\<forall> i_id754::int. (((0 <= i_id754) & (i_id754 < n)) \<longrightarrow> ((0 <= (Znth i_id754 l 0)) & ((Znth i_id754 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id755::int. (((0 <= i_id755) & (i_id755 < n)) \<longrightarrow> ((0 <= (Znth i_id755 l 0)) & ((Znth i_id755 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)) 0))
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
      (\<forall> i_id756::int. (((0 <= i_id756) & (i_id756 < n)) \<longrightarrow> ((0 <= (Znth i_id756 l 0)) & ((Znth i_id756 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id757::int. (((0 <= i_id757) & (i_id757 < n)) \<longrightarrow> ((0 <= (Znth i_id757 l 0)) & ((Znth i_id757 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i a i (0::int) n (replace_Znth i (Znth i l 0) ((zeros i :: (int list)) @ (sublist i n l :: (int list))) :: (int list)))))))"

abbreviation arr_sum_update_which_implies_wit_1 :: "bool" where
  "arr_sum_update_which_implies_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int).
      ((0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      ((  (IntArray.full a n ((zeros i :: (int list)) @ (sublist i n l :: (int list))))) |-- (  (IntArray.missing_i a i (0::int) n ((zeros i :: (int list)) @ (sublist i n l :: (int list))))
  ** ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))))))) \<or>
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
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_2 :: "bool" where
  "arr_sum_pointer_safety_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i l 0)) & ((Znth i l 0) < 100)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''ret'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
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
      (\<forall> i_id760::int. (((0 <= i_id760) & (i_id760 < n)) \<longrightarrow> ((0 <= (Znth i_id760 l 0)) & ((Znth i_id760 l 0) < 100)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''endp'') # PTR |-> (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** (IntArray.full a n l)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_4 :: "bool" where
  "arr_sum_pointer_safety_wit_4 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id761::int. (((0 <= i_id761) & (i_id761 < n)) \<longrightarrow> ((0 <= (Znth i_id761 l 0)) & ((Znth i_id761 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''endp'') # PTR |-> (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id762::int. (((0 <= i_id762) & (i_id762 < n)) \<longrightarrow> ((0 <= (Znth i_id762 l 0)) & ((Znth i_id762 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''endp'') # PTR |-> (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_pointer_safety_wit_4_split_goal_1 :: "bool" where
  "arr_sum_pointer_safety_wit_4_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id763::int. (((0 <= i_id763) & (i_id763 < n)) \<longrightarrow> ((0 <= (Znth i_id763 l 0)) & ((Znth i_id763 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''endp'') # PTR |-> (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_4_split_goal_2 :: "bool" where
  "arr_sum_pointer_safety_wit_4_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id764::int. (((0 <= i_id764) & (i_id764 < n)) \<longrightarrow> ((0 <= (Znth i_id764 l 0)) & ((Znth i_id764 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
  ** ((cenv_variable_address qcp_selected_env ''endp'') # PTR |-> (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_5 :: "bool" where
  "arr_sum_pointer_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id765::int. (((0 <= i_id765) & (i_id765 < n)) \<longrightarrow> ((0 <= (Znth i_id765 l 0)) & ((Znth i_id765 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))
  ** ((cenv_variable_address qcp_selected_env ''endp'') # PTR |-> (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_6 :: "bool" where
  "arr_sum_pointer_safety_wit_6 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id766::int. (((0 <= i_id766) & (i_id766 < n)) \<longrightarrow> ((0 <= (Znth i_id766 l 0)) & ((Znth i_id766 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))
  ** ((cenv_variable_address qcp_selected_env ''endp'') # PTR |-> (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> i_id768::int. (((0 <= i_id768) & (i_id768 < n)) \<longrightarrow> ((0 <= (Znth i_id768 l 0)) & ((Znth i_id768 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id769::int. (((0 <= i_id769) & (i_id769 < n)) \<longrightarrow> ((0 <= (Znth i_id769 l 0)) & ((Znth i_id769 l 0) < 100)))) \<longrightarrow>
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
      (((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id771::int. (((0 <= i_id771) & (i_id771 < n)) \<longrightarrow> ((0 <= (Znth i_id771 l 0)) & ((Znth i_id771 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i ~= n)\<rceil>\<^sub>p &&
  \<lceil>((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id772::int. (((0 <= i_id772) & (i_id772 < n)) \<longrightarrow> ((0 <= (Znth i_id772 l 0)) & ((Znth i_id772 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      (((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id773::int. (((0 <= i_id773) & (i_id773 < n)) \<longrightarrow> ((0 <= (Znth i_id773 l 0)) & ((Znth i_id773 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(i ~= n)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_pointer_entail_wit_2_split_goal_1 :: "bool" where
  "arr_sum_pointer_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      (((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id774::int. (((0 <= i_id774) & (i_id774 < n)) \<longrightarrow> ((0 <= (Znth i_id774 l 0)) & ((Znth i_id774 l 0) < 100)))) \<longrightarrow>
      (i ~= n)))"

abbreviation arr_sum_pointer_entail_wit_3 :: "bool" where
  "arr_sum_pointer_entail_wit_3 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id775::int. (((0 <= i_id775) & (i_id775 < n)) \<longrightarrow> ((0 <= (Znth i_id775 l 0)) & ((Znth i_id775 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id776::int. (((0 <= i_id776) & (i_id776 < n)) \<longrightarrow> ((0 <= (Znth i_id776 l 0)) & ((Znth i_id776 l 0) < 100))))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id777::int. (((0 <= i_id777) & (i_id777 < n)) \<longrightarrow> ((0 <= (Znth i_id777 l 0)) & ((Znth i_id777 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_pointer_entail_wit_3_split_goal_1 :: "bool" where
  "arr_sum_pointer_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id778::int. (((0 <= i_id778) & (i_id778 < n)) \<longrightarrow> ((0 <= (Znth i_id778 l 0)) & ((Znth i_id778 l 0) < 100)))) \<longrightarrow>
      ((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))))"

abbreviation arr_sum_pointer_return_wit_1 :: "bool" where
  "arr_sum_pointer_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      (((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id779::int. (((0 <= i_id779) & (i_id779 < n)) \<longrightarrow> ((0 <= (Znth i_id779 l 0)) & ((Znth i_id779 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      (((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id780::int. (((0 <= i_id780) & (i_id780 < n)) \<longrightarrow> ((0 <= (Znth i_id780 l 0)) & ((Znth i_id780 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_pointer_return_wit_1_split_goal_1 :: "bool" where
  "arr_sum_pointer_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      (((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) = 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id781::int. (((0 <= i_id781) & (i_id781 < n)) \<longrightarrow> ((0 <= (Znth i_id781 l 0)) & ((Znth i_id781 l 0) < 100)))) \<longrightarrow>
      (ret = (sum l :: int))))"

abbreviation arr_sum_pointer_partial_solve_wit_1 :: "bool" where
  "arr_sum_pointer_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      ((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id782::int. (((0 <= i_id782) & (i_id782 < n)) \<longrightarrow> ((0 <= (Znth i_id782 l 0)) & ((Znth i_id782 l 0) < 100)))) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i ~= n)\<rceil>\<^sub>p &&
  \<lceil>((((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id783::int. (((0 <= i_id783) & (i_id783 < n)) \<longrightarrow> ((0 <= (Znth i_id783 l 0)) & ((Znth i_id783 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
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
