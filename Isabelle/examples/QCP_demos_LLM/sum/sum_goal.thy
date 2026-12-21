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
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id620::int. (((0 <= i_id620) & (i_id620 < n)) \<longrightarrow> ((0 <= (Znth i_id620 l 0)) & ((Znth i_id620 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id621::int. (((0 <= i_id621) & (i_id621 < n)) \<longrightarrow> ((0 <= (Znth i_id621 l 0)) & ((Znth i_id621 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_safety_wit_3_split_goal_1 :: "bool" where
  "arr_sum_safety_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id622::int. (((0 <= i_id622) & (i_id622 < n)) \<longrightarrow> ((0 <= (Znth i_id622 l 0)) & ((Znth i_id622 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_safety_wit_3_split_goal_2 :: "bool" where
  "arr_sum_safety_wit_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id623::int. (((0 <= i_id623) & (i_id623 < n)) \<longrightarrow> ((0 <= (Znth i_id623 l 0)) & ((Znth i_id623 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_safety_wit_4 :: "bool" where
  "arr_sum_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id624::int. (((0 <= i_id624) & (i_id624 < n)) \<longrightarrow> ((0 <= (Znth i_id624 l 0)) & ((Znth i_id624 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_safety_wit_5 :: "bool" where
  "arr_sum_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id625::int. (((0 <= i_id625) & (i_id625 < n)) \<longrightarrow> ((0 <= (Znth i_id625 l 0)) & ((Znth i_id625 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> i_id627::int. (((0 <= i_id627) & (i_id627 < n)) \<longrightarrow> ((0 <= (Znth i_id627 l 0)) & ((Znth i_id627 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id628::int. (((0 <= i_id628) & (i_id628 < n)) \<longrightarrow> ((0 <= (Znth i_id628 l 0)) & ((Znth i_id628 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id630::int. (((0 <= i_id630) & (i_id630 < n)) \<longrightarrow> ((0 <= (Znth i_id630 l 0)) & ((Znth i_id630 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id631::int. (((0 <= i_id631) & (i_id631 < n)) \<longrightarrow> ((0 <= (Znth i_id631 l 0)) & ((Znth i_id631 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id632::int. (((0 <= i_id632) & (i_id632 < n)) \<longrightarrow> ((0 <= (Znth i_id632 l 0)) & ((Znth i_id632 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id633::int. (((0 <= i_id633) & (i_id633 < n)) \<longrightarrow> ((0 <= (Znth i_id633 l 0)) & ((Znth i_id633 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id634::int. (((0 <= i_id634) & (i_id634 < n)) \<longrightarrow> ((0 <= (Znth i_id634 l 0)) & ((Znth i_id634 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id635::int. (((0 <= i_id635) & (i_id635 < n)) \<longrightarrow> ((0 <= (Znth i_id635 l 0)) & ((Znth i_id635 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id636::int. (((0 <= i_id636) & (i_id636 < n)) \<longrightarrow> ((0 <= (Znth i_id636 l 0)) & ((Znth i_id636 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id637::int. (((0 <= i_id637) & (i_id637 < n)) \<longrightarrow> ((0 <= (Znth i_id637 l 0)) & ((Znth i_id637 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id638::int. (((0 <= i_id638) & (i_id638 < n)) \<longrightarrow> ((0 <= (Znth i_id638 l 0)) & ((Znth i_id638 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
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
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id644::int. (((0 <= i_id644) & (i_id644 < n)) \<longrightarrow> ((0 <= (Znth i_id644 l 0)) & ((Znth i_id644 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_7 :: "bool" where
  "arr_sum_do_while_safety_wit_7 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id645::int. (((0 <= i_id645) & (i_id645 < n)) \<longrightarrow> ((0 <= (Znth i_id645 l 0)) & ((Znth i_id645 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id646::int. (((0 <= i_id646) & (i_id646 < n)) \<longrightarrow> ((0 <= (Znth i_id646 l 0)) & ((Znth i_id646 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id647::int. (((0 <= i_id647) & (i_id647 < n)) \<longrightarrow> ((0 <= (Znth i_id647 l 0)) & ((Znth i_id647 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_do_while_safety_wit_8_split_goal_1 :: "bool" where
  "arr_sum_do_while_safety_wit_8_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id648::int. (((0 <= i_id648) & (i_id648 < n)) \<longrightarrow> ((0 <= (Znth i_id648 l 0)) & ((Znth i_id648 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_safety_wit_8_split_goal_2 :: "bool" where
  "arr_sum_do_while_safety_wit_8_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id649::int. (((0 <= i_id649) & (i_id649 < n)) \<longrightarrow> ((0 <= (Znth i_id649 l 0)) & ((Znth i_id649 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_do_while_entail_wit_1 :: "bool" where
  "arr_sum_do_while_entail_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id650::int. (((0 <= i_id650) & (i_id650 < n)) \<longrightarrow> ((0 <= (Znth i_id650 l 0)) & ((Znth i_id650 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id651::int. (((0 <= i_id651) & (i_id651 < n)) \<longrightarrow> ((0 <= (Znth i_id651 l 0)) & ((Znth i_id651 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id652::int. (((0 <= i_id652) & (i_id652 < n)) \<longrightarrow> ((0 <= (Znth i_id652 l 0)) & ((Znth i_id652 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id653::int. (((0 <= i_id653) & (i_id653 < n)) \<longrightarrow> ((0 <= (Znth i_id653 l 0)) & ((Znth i_id653 l 0) < 100)))) \<longrightarrow>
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
  \<lceil>(\<forall> i_id655::int. (((0 <= i_id655) & (i_id655 < n)) \<longrightarrow> ((0 <= (Znth i_id655 l 0)) & ((Znth i_id655 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>((0 + (Znth 0 l 0)) = (sum (sublist (0::int) ((0::int) + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id656::int. (((0 <= i_id656) & (i_id656 < n)) \<longrightarrow> ((0 <= (Znth i_id656 l 0)) & ((Znth i_id656 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id658::int. (((0 <= i_id658) & (i_id658 < n)) \<longrightarrow> ((0 <= (Znth i_id658 l 0)) & ((Znth i_id658 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id659::int. (((0 <= i_id659) & (i_id659 < n)) \<longrightarrow> ((0 <= (Znth i_id659 l 0)) & ((Znth i_id659 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id660::int. (((0 <= i_id660) & (i_id660 < n)) \<longrightarrow> ((0 <= (Znth i_id660 l 0)) & ((Znth i_id660 l 0) < 100)))) \<longrightarrow>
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
  \<lceil>(\<forall> i_id662::int. (((0 <= i_id662) & (i_id662 < n)) \<longrightarrow> ((0 <= (Znth i_id662 l 0)) & ((Znth i_id662 l 0) < 100))))\<rceil>\<^sub>p
  &&  ((a + (0 * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth 0 l 0))
  ** (IntArray.missing_i a (0::int) (0::int) n l)))))"

abbreviation arr_sum_do_while_partial_solve_wit_2 :: "bool" where
  "arr_sum_do_while_partial_solve_wit_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i ~= n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id663::int. (((0 <= i_id663) & (i_id663 < n)) \<longrightarrow> ((0 <= (Znth i_id663 l 0)) & ((Znth i_id663 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i ~= n)\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id664::int. (((0 <= i_id664) & (i_id664 < n)) \<longrightarrow> ((0 <= (Znth i_id664 l 0)) & ((Znth i_id664 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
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
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id667::int. (((0 <= i_id667) & (i_id667 < n)) \<longrightarrow> ((0 <= (Znth i_id667 l 0)) & ((Znth i_id667 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id668::int. (((0 <= i_id668) & (i_id668 < n)) \<longrightarrow> ((0 <= (Znth i_id668 l 0)) & ((Znth i_id668 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_for_safety_wit_3_split_goal_1 :: "bool" where
  "arr_sum_for_safety_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id669::int. (((0 <= i_id669) & (i_id669 < n)) \<longrightarrow> ((0 <= (Znth i_id669 l 0)) & ((Znth i_id669 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_safety_wit_3_split_goal_2 :: "bool" where
  "arr_sum_for_safety_wit_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id670::int. (((0 <= i_id670) & (i_id670 < n)) \<longrightarrow> ((0 <= (Znth i_id670 l 0)) & ((Znth i_id670 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_safety_wit_4 :: "bool" where
  "arr_sum_for_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id671::int. (((0 <= i_id671) & (i_id671 < n)) \<longrightarrow> ((0 <= (Znth i_id671 l 0)) & ((Znth i_id671 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_for_safety_wit_5 :: "bool" where
  "arr_sum_for_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id672::int. (((0 <= i_id672) & (i_id672 < n)) \<longrightarrow> ((0 <= (Znth i_id672 l 0)) & ((Znth i_id672 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> i_id674::int. (((0 <= i_id674) & (i_id674 < n)) \<longrightarrow> ((0 <= (Znth i_id674 l 0)) & ((Znth i_id674 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id675::int. (((0 <= i_id675) & (i_id675 < n)) \<longrightarrow> ((0 <= (Znth i_id675 l 0)) & ((Znth i_id675 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id677::int. (((0 <= i_id677) & (i_id677 < n)) \<longrightarrow> ((0 <= (Znth i_id677 l 0)) & ((Znth i_id677 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id678::int. (((0 <= i_id678) & (i_id678 < n)) \<longrightarrow> ((0 <= (Znth i_id678 l 0)) & ((Znth i_id678 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id679::int. (((0 <= i_id679) & (i_id679 < n)) \<longrightarrow> ((0 <= (Znth i_id679 l 0)) & ((Znth i_id679 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id680::int. (((0 <= i_id680) & (i_id680 < n)) \<longrightarrow> ((0 <= (Znth i_id680 l 0)) & ((Znth i_id680 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id681::int. (((0 <= i_id681) & (i_id681 < n)) \<longrightarrow> ((0 <= (Znth i_id681 l 0)) & ((Znth i_id681 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id682::int. (((0 <= i_id682) & (i_id682 < n)) \<longrightarrow> ((0 <= (Znth i_id682 l 0)) & ((Znth i_id682 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id683::int. (((0 <= i_id683) & (i_id683 < n)) \<longrightarrow> ((0 <= (Znth i_id683 l 0)) & ((Znth i_id683 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id684::int. (((0 <= i_id684) & (i_id684 < n)) \<longrightarrow> ((0 <= (Znth i_id684 l 0)) & ((Znth i_id684 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id685::int. (((0 <= i_id685) & (i_id685 < n)) \<longrightarrow> ((0 <= (Znth i_id685 l 0)) & ((Znth i_id685 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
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
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id688::int. (((0 <= i_id688) & (i_id688 < n)) \<longrightarrow> ((0 <= (Znth i_id688 l 0)) & ((Znth i_id688 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id689::int. (((0 <= i_id689) & (i_id689 < n)) \<longrightarrow> ((0 <= (Znth i_id689 l 0)) & ((Znth i_id689 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_which_implies_safety_wit_3_split_goal_1 :: "bool" where
  "arr_sum_which_implies_safety_wit_3_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id690::int. (((0 <= i_id690) & (i_id690 < n)) \<longrightarrow> ((0 <= (Znth i_id690 l 0)) & ((Znth i_id690 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_which_implies_safety_wit_3_split_goal_2 :: "bool" where
  "arr_sum_which_implies_safety_wit_3_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id691::int. (((0 <= i_id691) & (i_id691 < n)) \<longrightarrow> ((0 <= (Znth i_id691 l 0)) & ((Znth i_id691 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_which_implies_safety_wit_4 :: "bool" where
  "arr_sum_which_implies_safety_wit_4 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id692::int. (((0 <= i_id692) & (i_id692 < n)) \<longrightarrow> ((0 <= (Znth i_id692 l 0)) & ((Znth i_id692 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_which_implies_safety_wit_5 :: "bool" where
  "arr_sum_which_implies_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id693::int. (((0 <= i_id693) & (i_id693 < n)) \<longrightarrow> ((0 <= (Znth i_id693 l 0)) & ((Znth i_id693 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> i_id695::int. (((0 <= i_id695) & (i_id695 < n)) \<longrightarrow> ((0 <= (Znth i_id695 l 0)) & ((Znth i_id695 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id696::int. (((0 <= i_id696) & (i_id696 < n)) \<longrightarrow> ((0 <= (Znth i_id696 l 0)) & ((Znth i_id696 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id698::int. (((0 <= i_id698) & (i_id698 < n)) \<longrightarrow> ((0 <= (Znth i_id698 l 0)) & ((Znth i_id698 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id699::int. (((0 <= i_id699) & (i_id699 < n)) \<longrightarrow> ((0 <= (Znth i_id699 l 0)) & ((Znth i_id699 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id700::int. (((0 <= i_id700) & (i_id700 < n)) \<longrightarrow> ((0 <= (Znth i_id700 l 0)) & ((Znth i_id700 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id701::int. (((0 <= i_id701) & (i_id701 < n)) \<longrightarrow> ((0 <= (Znth i_id701 l 0)) & ((Znth i_id701 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id702::int. (((0 <= i_id702) & (i_id702 < n)) \<longrightarrow> ((0 <= (Znth i_id702 l 0)) & ((Znth i_id702 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id703::int. (((0 <= i_id703) & (i_id703 < n)) \<longrightarrow> ((0 <= (Znth i_id703 l 0)) & ((Znth i_id703 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id704::int. (((0 <= i_id704) & (i_id704 < n)) \<longrightarrow> ((0 <= (Znth i_id704 l 0)) & ((Znth i_id704 l 0) < 100)))) \<longrightarrow>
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
      (\<forall> i_id705::int. (((0 <= i_id705) & (i_id705 < n)) \<longrightarrow> ((0 <= (Znth i_id705 l 0)) & ((Znth i_id705 l 0) < 100)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id706::int. (((0 <= i_id706) & (i_id706 < n)) \<longrightarrow> ((0 <= (Znth i_id706 l 0)) & ((Znth i_id706 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
  ** (IntArray.missing_i a i (0::int) n l)))))"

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
(\<forall> (l::(int list)) (n::int) (a::int) (l1::(int list)) (i::int) (ret::int).
      ((i < n) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (n = (Zlength l1)) \<longrightarrow>
      (\<forall> i_id709::int. (((0 <= i_id709) & (i_id709 < n)) \<longrightarrow> ((0 <= (Znth i_id709 l 0)) & ((Znth i_id709 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id711::int. (((i <= k_id711) & (k_id711 < n)) \<longrightarrow> ((Znth k_id711 l1 0) = (Znth k_id711 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l1 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id712::int. (((0 <= i_id712) & (i_id712 < n)) \<longrightarrow> ((0 <= (Znth i_id712 l 0)) & ((Znth i_id712 l 0) < 100)))) \<longrightarrow>
      (\<forall> k_id713::int. (((0 <= k_id713) & (k_id713 < i)) \<longrightarrow> ((Znth k_id713 l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id714::int. (((i <= k_id714) & (k_id714 < n)) \<longrightarrow> ((Znth k_id714 l1 0) = (Znth k_id714 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l1 0)) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id715::int. (((0 <= i_id715) & (i_id715 < n)) \<longrightarrow> ((0 <= (Znth i_id715 l 0)) & ((Znth i_id715 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id717::int. (((i <= k_id717) & (k_id717 < n)) \<longrightarrow> ((Znth k_id717 l1 0) = (Znth k_id717 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l1 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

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
      (\<forall> i_id718::int. (((0 <= i_id718) & (i_id718 < n)) \<longrightarrow> ((0 <= (Znth i_id718 l 0)) & ((Znth i_id718 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id720::int. (((i <= k_id720) & (k_id720 < n)) \<longrightarrow> ((Znth k_id720 l1 0) = (Znth k_id720 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l1 0)))\<rceil>\<^sub>p))))"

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
      (\<forall> i_id721::int. (((0 <= i_id721) & (i_id721 < n)) \<longrightarrow> ((0 <= (Znth i_id721 l 0)) & ((Znth i_id721 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id723::int. (((i <= k_id723) & (k_id723 < n)) \<longrightarrow> ((Znth k_id723 l1 0) = (Znth k_id723 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l1 0)))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id724::int. (((0 <= i_id724) & (i_id724 < n)) \<longrightarrow> ((0 <= (Znth i_id724 l 0)) & ((Znth i_id724 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id726::int. (((i <= k_id726) & (k_id726 < n)) \<longrightarrow> ((Znth k_id726 l1 0) = (Znth k_id726 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (0::int) l1 :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l1 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id727::int. (((0 <= i_id727) & (i_id727 < n)) \<longrightarrow> ((0 <= (Znth i_id727 l 0)) & ((Znth i_id727 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id729::int. (((i <= k_id729) & (k_id729 < n)) \<longrightarrow> ((Znth k_id729 l1 0) = (Znth k_id729 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (0::int) l1 :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l1 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> i_id731::int. (((0 <= i_id731) & (i_id731 < n)) \<longrightarrow> ((0 <= (Znth i_id731 l 0)) & ((Znth i_id731 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k l1 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id733::int. (((0 <= k_id733) & (k_id733 < n)) \<longrightarrow> ((Znth k_id733 l1 0) = (Znth k_id733 l 0))))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l1)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id734::int. (((0 <= i_id734) & (i_id734 < n)) \<longrightarrow> ((0 <= (Znth i_id734 l 0)) & ((Znth i_id734 l 0) < 100)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id735::int. (((0 <= k_id735) & (k_id735 < n)) \<longrightarrow> ((Znth k_id735 l 0) = (Znth k_id735 l 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id736::int. (((0 <= k_id736) & (k_id736 < 0)) \<longrightarrow> ((Znth k_id736 l 0) = 0)))\<rceil>\<^sub>p &&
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
      (\<forall> i_id744::int. (((0 <= i_id744) & (i_id744 < n)) \<longrightarrow> ((0 <= (Znth i_id744 l 0)) & ((Znth i_id744 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id746::int. (((i <= k_id746) & (k_id746 < n)) \<longrightarrow> ((Znth k_id746 l1 0) = (Znth k_id746 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n (replace_Znth i (0::int) l1 :: (int list)))) |-- (  EX l1_2::(int list).
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l1_2))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id747::int. (((0 <= i_id747) & (i_id747 < n)) \<longrightarrow> ((0 <= (Znth i_id747 l 0)) & ((Znth i_id747 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id748::int. (((0 <= k_id748) & (k_id748 < (i + 1))) \<longrightarrow> ((Znth k_id748 l1_2 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id749::int. ((((i + 1) <= k_id749) & (k_id749 < n)) \<longrightarrow> ((Znth k_id749 l1_2 0) = (Znth k_id749 l 0))))\<rceil>\<^sub>p &&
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
      (\<forall> i_id750::int. (((0 <= i_id750) & (i_id750 < n)) \<longrightarrow> ((0 <= (Znth i_id750 l 0)) & ((Znth i_id750 l 0) < 100)))) \<longrightarrow>
      (\<forall> k_id751::int. (((0 <= k_id751) & (k_id751 < i)) \<longrightarrow> ((Znth k_id751 l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id752::int. (((i <= k_id752) & (k_id752 < n)) \<longrightarrow> ((Znth k_id752 l1 0) = (Znth k_id752 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ret + (Znth i l1 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id753::int. ((((i + 1) <= k_id753) & (k_id753 < n)) \<longrightarrow> ((Znth k_id753 (replace_Znth i (0::int) l1 :: (int list)) 0) = (Znth k_id753 l 0))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id754::int. (((0 <= k_id754) & (k_id754 < (i + 1))) \<longrightarrow> ((Znth k_id754 (replace_Znth i (0::int) l1 :: (int list)) 0) = 0)))\<rceil>\<^sub>p &&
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
      (\<forall> i_id755::int. (((0 <= i_id755) & (i_id755 < n)) \<longrightarrow> ((0 <= (Znth i_id755 l 0)) & ((Znth i_id755 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id757::int. (((i <= k_id757) & (k_id757 < n)) \<longrightarrow> ((Znth k_id757 l1 0) = (Znth k_id757 l 0)))) \<longrightarrow>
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
      (\<forall> i_id758::int. (((0 <= i_id758) & (i_id758 < n)) \<longrightarrow> ((0 <= (Znth i_id758 l 0)) & ((Znth i_id758 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id760::int. (((i <= k_id760) & (k_id760 < n)) \<longrightarrow> ((Znth k_id760 l1 0) = (Znth k_id760 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (\<forall> k_id761::int. ((((i + 1) <= k_id761) & (k_id761 < n)) \<longrightarrow> ((Znth k_id761 (replace_Znth i (0::int) l1 :: (int list)) 0) = (Znth k_id761 l 0))))))"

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
      (\<forall> i_id762::int. (((0 <= i_id762) & (i_id762 < n)) \<longrightarrow> ((0 <= (Znth i_id762 l 0)) & ((Znth i_id762 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id764::int. (((i <= k_id764) & (k_id764 < n)) \<longrightarrow> ((Znth k_id764 l1 0) = (Znth k_id764 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (\<forall> k_id765::int. (((0 <= k_id765) & (k_id765 < (i + 1))) \<longrightarrow> ((Znth k_id765 (replace_Znth i (0::int) l1 :: (int list)) 0) = 0)))))"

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
      (\<forall> i_id766::int. (((0 <= i_id766) & (i_id766 < n)) \<longrightarrow> ((0 <= (Znth i_id766 l 0)) & ((Znth i_id766 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id768::int. (((i <= k_id768) & (k_id768 < n)) \<longrightarrow> ((Znth k_id768 l1 0) = (Znth k_id768 l 0)))) \<longrightarrow>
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
      (\<forall> i_id769::int. (((0 <= i_id769) & (i_id769 < n)) \<longrightarrow> ((0 <= (Znth i_id769 l 0)) & ((Znth i_id769 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id771::int. (((i <= k_id771) & (k_id771 < n)) \<longrightarrow> ((Znth k_id771 l1 0) = (Znth k_id771 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)) |-- (  EX l1_2::(int list).
  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l1_2))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id772::int. (((0 <= i_id772) & (i_id772 < n)) \<longrightarrow> ((Znth i_id772 l1_2 0) = 0)))\<rceil>\<^sub>p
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
      (\<forall> i_id773::int. (((0 <= i_id773) & (i_id773 < n)) \<longrightarrow> ((0 <= (Znth i_id773 l 0)) & ((Znth i_id773 l 0) < 100)))) \<longrightarrow>
      (\<forall> k_id774::int. (((0 <= k_id774) & (k_id774 < i)) \<longrightarrow> ((Znth k_id774 l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id775::int. (((i <= k_id775) & (k_id775 < n)) \<longrightarrow> ((Znth k_id775 l1 0) = (Znth k_id775 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> i_id776::int. (((0 <= i_id776) & (i_id776 < n)) \<longrightarrow> ((Znth i_id776 l1 0) = 0)))\<rceil>\<^sub>p &&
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
      (\<forall> i_id777::int. (((0 <= i_id777) & (i_id777 < n)) \<longrightarrow> ((0 <= (Znth i_id777 l 0)) & ((Znth i_id777 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id779::int. (((i <= k_id779) & (k_id779 < n)) \<longrightarrow> ((Znth k_id779 l1 0) = (Znth k_id779 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (\<forall> i_id780::int. (((0 <= i_id780) & (i_id780 < n)) \<longrightarrow> ((Znth i_id780 l1 0) = 0)))))"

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
      (\<forall> i_id781::int. (((0 <= i_id781) & (i_id781 < n)) \<longrightarrow> ((0 <= (Znth i_id781 l 0)) & ((Znth i_id781 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id783::int. (((i <= k_id783) & (k_id783 < n)) \<longrightarrow> ((Znth k_id783 l1 0) = (Znth k_id783 l 0)))) \<longrightarrow>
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
      (\<forall> i_id784::int. (((0 <= i_id784) & (i_id784 < n)) \<longrightarrow> ((0 <= (Znth i_id784 l 0)) & ((Znth i_id784 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id786::int. (((i <= k_id786) & (k_id786 < n)) \<longrightarrow> ((Znth k_id786 l1 0) = (Znth k_id786 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id787::int. (((0 <= i_id787) & (i_id787 < n)) \<longrightarrow> ((0 <= (Znth i_id787 l 0)) & ((Znth i_id787 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id788::int. (((0 <= k_id788) & (k_id788 < i)) \<longrightarrow> ((Znth k_id788 l1 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id789::int. (((i <= k_id789) & (k_id789 < n)) \<longrightarrow> ((Znth k_id789 l1 0) = (Znth k_id789 l 0))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l1 0))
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
      (\<forall> i_id790::int. (((0 <= i_id790) & (i_id790 < n)) \<longrightarrow> ((0 <= (Znth i_id790 l 0)) & ((Znth i_id790 l 0) < 100)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k l1 0) = 0))) \<longrightarrow>
      (\<forall> k_id792::int. (((i <= k_id792) & (k_id792 < n)) \<longrightarrow> ((Znth k_id792 l1 0) = (Znth k_id792 l 0)))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l1)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l1))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id793::int. (((0 <= i_id793) & (i_id793 < n)) \<longrightarrow> ((0 <= (Znth i_id793 l 0)) & ((Znth i_id793 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id794::int. (((0 <= k_id794) & (k_id794 < i)) \<longrightarrow> ((Znth k_id794 l1 0) = 0)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id795::int. (((i <= k_id795) & (k_id795 < n)) \<longrightarrow> ((Znth k_id795 l1 0) = (Znth k_id795 l 0))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i a i (0::int) n l1)))))"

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
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id798::int. (((0 <= i_id798) & (i_id798 < n)) \<longrightarrow> ((0 <= (Znth i_id798 l 0)) & ((Znth i_id798 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''endp'') # PTR |-> endp)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)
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
      (endp ~= (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (\<forall> i_id799::int. (((0 <= i_id799) & (i_id799 < n)) \<longrightarrow> ((0 <= (Znth i_id799 l 0)) & ((Znth i_id799 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''endp'') # PTR |-> endp)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (\<forall> i_id800::int. (((0 <= i_id800) & (i_id800 < n)) \<longrightarrow> ((0 <= (Znth i_id800 l 0)) & ((Znth i_id800 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''endp'') # PTR |-> endp)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p)))))"

abbreviation arr_sum_pointer_safety_wit_4_split_goal_1 :: "bool" where
  "arr_sum_pointer_safety_wit_4_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (\<forall> i_id801::int. (((0 <= i_id801) & (i_id801 < n)) \<longrightarrow> ((0 <= (Znth i_id801 l 0)) & ((Znth i_id801 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''endp'') # PTR |-> endp)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((ret + (Znth i l 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_4_split_goal_2 :: "bool" where
  "arr_sum_pointer_safety_wit_4_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (\<forall> i_id802::int. (((0 <= i_id802) & (i_id802 < n)) \<longrightarrow> ((0 <= (Znth i_id802 l 0)) & ((Znth i_id802 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''endp'') # PTR |-> endp)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> ret)) |-- (  \<lceil>((INT_MIN) <= (ret + (Znth i l 0)))\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_5 :: "bool" where
  "arr_sum_pointer_safety_wit_5 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (\<forall> i_id803::int. (((0 <= i_id803) & (i_id803 < n)) \<longrightarrow> ((0 <= (Znth i_id803 l 0)) & ((Znth i_id803 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''endp'') # PTR |-> endp)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation arr_sum_pointer_safety_wit_6 :: "bool" where
  "arr_sum_pointer_safety_wit_6 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (\<forall> i_id804::int. (((0 <= i_id804) & (i_id804 < n)) \<longrightarrow> ((0 <= (Znth i_id804 l 0)) & ((Znth i_id804 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''endp'') # PTR |-> endp)
  ** ((cenv_variable_address qcp_selected_env ''ret'') # INT |-> (ret + (Znth i l 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  \<lceil>(\<forall> i_id806::int. (((0 <= i_id806) & (i_id806 < n)) \<longrightarrow> ((0 <= (Znth i_id806 l 0)) & ((Znth i_id806 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>((a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))\<rceil>\<^sub>p &&
  \<lceil>(0 = (sum (sublist (0::int) (0::int) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (\<forall> i_id807::int. (((0 <= i_id807) & (i_id807 < n)) \<longrightarrow> ((0 <= (Znth i_id807 l 0)) & ((Znth i_id807 l 0) < 100)))) \<longrightarrow>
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
      ((((endp - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id810::int. (((0 <= i_id810) & (i_id810 < n)) \<longrightarrow> ((0 <= (Znth i_id810 l 0)) & ((Znth i_id810 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(endp ~= (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id811::int. (((0 <= i_id811) & (i_id811 < n)) \<longrightarrow> ((0 <= (Znth i_id811 l 0)) & ((Znth i_id811 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((((endp - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id812::int. (((0 <= i_id812) & (i_id812 < n)) \<longrightarrow> ((0 <= (Znth i_id812 l 0)) & ((Znth i_id812 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(endp ~= (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_pointer_entail_wit_2_split_goal_1 :: "bool" where
  "arr_sum_pointer_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((((endp - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id813::int. (((0 <= i_id813) & (i_id813 < n)) \<longrightarrow> ((0 <= (Znth i_id813 l 0)) & ((Znth i_id813 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (endp ~= (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))))"

abbreviation arr_sum_pointer_entail_wit_2_split_goal_2 :: "bool" where
  "arr_sum_pointer_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((((endp - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) ~= 0) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id814::int. (((0 <= i_id814) & (i_id814 < n)) \<longrightarrow> ((0 <= (Znth i_id814 l 0)) & ((Znth i_id814 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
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
      (endp ~= (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (\<forall> i_id815::int. (((0 <= i_id815) & (i_id815 < n)) \<longrightarrow> ((0 <= (Znth i_id815 l 0)) & ((Znth i_id815 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id816::int. (((0 <= i_id816) & (i_id816 < n)) \<longrightarrow> ((0 <= (Znth i_id816 l 0)) & ((Znth i_id816 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))\<rceil>\<^sub>p &&
  \<lceil>((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (\<forall> i_id817::int. (((0 <= i_id817) & (i_id817 < n)) \<longrightarrow> ((0 <= (Znth i_id817 l 0)) & ((Znth i_id817 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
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
      (endp ~= (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (\<forall> i_id818::int. (((0 <= i_id818) & (i_id818 < n)) \<longrightarrow> ((0 <= (Znth i_id818 l 0)) & ((Znth i_id818 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((ret + (Znth i l 0)) = (sum (sublist (0::int) (i + 1) l :: (int list)) :: int))))"

abbreviation arr_sum_pointer_return_wit_1 :: "bool" where
  "arr_sum_pointer_return_wit_1 \<equiv>
    (
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((((endp - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) = 0) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id819::int. (((0 <= i_id819) & (i_id819 < n)) \<longrightarrow> ((0 <= (Znth i_id819 l 0)) & ((Znth i_id819 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  (IntArray.full a n l)))))) \<or>
(
(\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((((endp - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) = 0) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id820::int. (((0 <= i_id820) & (i_id820 < n)) \<longrightarrow> ((0 <= (Znth i_id820 l 0)) & ((Znth i_id820 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ret = (sum l :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation arr_sum_pointer_return_wit_1_split_goal_1 :: "bool" where
  "arr_sum_pointer_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((((endp - (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<div> (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))) = 0) \<longrightarrow>
      (0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> i_id821::int. (((0 <= i_id821) & (i_id821 < n)) \<longrightarrow> ((0 <= (Znth i_id821 l 0)) & ((Znth i_id821 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      (ret = (sum l :: int))))"

abbreviation arr_sum_pointer_partial_solve_wit_1 :: "bool" where
  "arr_sum_pointer_partial_solve_wit_1 \<equiv>
    (\<forall> (l::(int list)) (n::int) (a::int) (i::int) (endp::int) (ret::int).
      ((0 < n) \<longrightarrow>
      (n < 100) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (endp ~= (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (\<forall> i_id822::int. (((0 <= i_id822) & (i_id822 < n)) \<longrightarrow> ((0 <= (Znth i_id822 l 0)) & ((Znth i_id822 l 0) < 100)))) \<longrightarrow>
      (n = (Zlength l)) \<longrightarrow>
      (endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int))))) \<longrightarrow>
      (ret = (sum (sublist (0::int) i l :: (int list)) :: int)) \<longrightarrow>
      ((  (IntArray.full a n l)) |-- (  \<lceil>(0 < n)\<rceil>\<^sub>p &&
  \<lceil>(n < 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(endp ~= (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id823::int. (((0 <= i_id823) & (i_id823 < n)) \<longrightarrow> ((0 <= (Znth i_id823 l 0)) & ((Znth i_id823 l 0) < 100))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength l))\<rceil>\<^sub>p &&
  \<lceil>(endp = (a + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))))\<rceil>\<^sub>p &&
  \<lceil>(ret = (sum (sublist (0::int) i l :: (int list)) :: int))\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i l 0))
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
