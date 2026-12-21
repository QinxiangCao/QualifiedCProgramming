theory P027_1800D_remove_two_letters_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P027_1800D_remove_two_letters_lib"
begin

named_theorems P027_1800D_remove_two_letters_goal_vc_proofs "Primary VC proofs"

locale P027_1800D_remove_two_letters_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int).
      ((3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''answer'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((n - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (n - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int).
      ((3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''answer'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int).
      ((3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''answer'') # INT |-> (n - 1))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (i::int) (answer::int).
      ((3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''answer'') # INT |-> answer)
  ** (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((i + 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 2))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (i::int) (answer::int).
      ((3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''answer'') # INT |-> answer)
  ** (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (i::int) (answer::int).
      (((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''answer'') # INT |-> answer)) |-- (  \<lceil>((i + 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 2))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (i::int) (answer::int).
      (((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''answer'') # INT |-> answer)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''answer'') # INT |-> answer)) |-- (  \<lceil>((answer - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (answer - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''answer'') # INT |-> answer)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''answer'') # INT |-> (answer - 1))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''answer'') # INT |-> (answer - 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''answer'') # INT |-> answer)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''answer'') # INT |-> answer)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (n::int).
      ((3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(3 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0 + 2) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (EqualGapTwoCount text (0::int) :: int))\<rceil>\<^sub>p &&
  \<lceil>((EqualGapTwoCount text (0::int) :: int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((n - 1) = ((n - 1) - (EqualGapTwoCount text (0::int) :: int)))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (n - 1))\<rceil>\<^sub>p &&
  \<lceil>((n - 1) <= (n - 1))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (n::int).
      ((3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> i_id469::int. (((0 <= i_id469) & (i_id469 < (Zlength text))) \<longrightarrow> ((97 <= (Znth i_id469 text 0)) & ((Znth i_id469 text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((n - 1) = ((n - 1) - (EqualGapTwoCount text (0::int) :: int)))\<rceil>\<^sub>p &&
  \<lceil>((EqualGapTwoCount text (0::int) :: int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (EqualGapTwoCount text (0::int) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (n::int).
      ((3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      ((n - 1) = ((n - 1) - (EqualGapTwoCount text (0::int) :: int)))))"

abbreviation solver_entail_wit_1_split_goal_2 :: "bool" where
  "solver_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (text::(int list)) (n::int).
      ((3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      ((EqualGapTwoCount text (0::int) :: int) <= 0)))"

abbreviation solver_entail_wit_1_split_goal_3 :: "bool" where
  "solver_entail_wit_1_split_goal_3 \<equiv>
    (\<forall> (text::(int list)) (n::int).
      ((3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= (EqualGapTwoCount text (0::int) :: int))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(3 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id474::int. (((0 <= k_id474) & (k_id474 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id474 text 0)) & ((Znth k_id474 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(((i + 1) + 2) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (EqualGapTwoCount text (i + 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>((EqualGapTwoCount text (i + 1) :: int) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((answer - 1) = ((n - 1) - (EqualGapTwoCount text (i + 1) :: int)))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (answer - 1))\<rceil>\<^sub>p &&
  \<lceil>((answer - 1) <= (n - 1))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k_id475::int. (((0 <= k_id475) & (k_id475 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id475 text 0)) & ((Znth k_id475 text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= (answer - 1))\<rceil>\<^sub>p &&
  \<lceil>((answer - 1) = ((n - 1) - (EqualGapTwoCount text (i + 1) :: int)))\<rceil>\<^sub>p &&
  \<lceil>((EqualGapTwoCount text (i + 1) :: int) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (EqualGapTwoCount text (i + 1) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_1_split_goal_1 :: "bool" where
  "solver_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      (1 <= (answer - 1))))"

abbreviation solver_entail_wit_2_1_split_goal_2 :: "bool" where
  "solver_entail_wit_2_1_split_goal_2 \<equiv>
    (\<forall> (text::(int list)) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((answer - 1) = ((n - 1) - (EqualGapTwoCount text (i + 1) :: int)))))"

abbreviation solver_entail_wit_2_1_split_goal_3 :: "bool" where
  "solver_entail_wit_2_1_split_goal_3 \<equiv>
    (\<forall> (text::(int list)) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((EqualGapTwoCount text (i + 1) :: int) <= (i + 1))))"

abbreviation solver_entail_wit_2_1_split_goal_4 :: "bool" where
  "solver_entail_wit_2_1_split_goal_4 \<equiv>
    (\<forall> (text::(int list)) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      (0 <= (EqualGapTwoCount text (i + 1) :: int))))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(3 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id481::int. (((0 <= k_id481) & (k_id481 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id481 text 0)) & ((Znth k_id481 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(((i + 1) + 2) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (EqualGapTwoCount text (i + 1) :: int))\<rceil>\<^sub>p &&
  \<lceil>((EqualGapTwoCount text (i + 1) :: int) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(answer = ((n - 1) - (EqualGapTwoCount text (i + 1) :: int)))\<rceil>\<^sub>p &&
  \<lceil>(1 <= answer)\<rceil>\<^sub>p &&
  \<lceil>(answer <= (n - 1))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k_id482::int. (((0 <= k_id482) & (k_id482 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id482 text 0)) & ((Znth k_id482 text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(answer = ((n - 1) - (EqualGapTwoCount text (i + 1) :: int)))\<rceil>\<^sub>p &&
  \<lceil>((EqualGapTwoCount text (i + 1) :: int) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (EqualGapTwoCount text (i + 1) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text (i + 1) :: int)))))"

abbreviation solver_entail_wit_2_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_2_split_goal_2 \<equiv>
    (\<forall> (text::(int list)) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((EqualGapTwoCount text (i + 1) :: int) <= (i + 1))))"

abbreviation solver_entail_wit_2_2_split_goal_3 :: "bool" where
  "solver_entail_wit_2_2_split_goal_3 \<equiv>
    (\<forall> (text::(int list)) (n::int) (i::int) (answer::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      ((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      (0 <= (EqualGapTwoCount text (i + 1) :: int))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (n::int) (i::int) (answer::int).
      (((i + 2) >= n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(Spec text answer)\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (n::int) (i::int) (answer::int).
      (((i + 2) >= n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k_id487::int. (((0 <= k_id487) & (k_id487 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id487 text 0)) & ((Znth k_id487 text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec text answer)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (n::int) (i::int) (answer::int).
      (((i + 2) >= n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      (Spec text answer)))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (i::int) (answer::int).
      (((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((i + 2) < n)\<rceil>\<^sub>p &&
  \<lceil>(3 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id490::int. (((0 <= k_id490) & (k_id490 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id490 text 0)) & ((Znth k_id490 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 2) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (EqualGapTwoCount text i :: int))\<rceil>\<^sub>p &&
  \<lceil>((EqualGapTwoCount text i :: int) <= i)\<rceil>\<^sub>p &&
  \<lceil>(answer = ((n - 1) - (EqualGapTwoCount text i :: int)))\<rceil>\<^sub>p &&
  \<lceil>(1 <= answer)\<rceil>\<^sub>p &&
  \<lceil>(answer <= (n - 1))\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (text @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) (n + 1) (text @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (i::int) (answer::int).
      (((i + 2) < n) \<longrightarrow>
      (3 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 200000) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      ((i + 2) <= n) \<longrightarrow>
      (0 <= (EqualGapTwoCount text i :: int)) \<longrightarrow>
      ((EqualGapTwoCount text i :: int) <= i) \<longrightarrow>
      (answer = ((n - 1) - (EqualGapTwoCount text i :: int))) \<longrightarrow>
      (1 <= answer) \<longrightarrow>
      (answer <= (n - 1)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((i + 2) < n)\<rceil>\<^sub>p &&
  \<lceil>(3 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id492::int. (((0 <= k_id492) & (k_id492 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id492 text 0)) & ((Znth k_id492 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 2) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (EqualGapTwoCount text i :: int))\<rceil>\<^sub>p &&
  \<lceil>((EqualGapTwoCount text i :: int) <= i)\<rceil>\<^sub>p &&
  \<lceil>(answer = ((n - 1) - (EqualGapTwoCount text i :: int)))\<rceil>\<^sub>p &&
  \<lceil>(1 <= answer)\<rceil>\<^sub>p &&
  \<lceil>(answer <= (n - 1))\<rceil>\<^sub>p
  &&  (store_char (s + ((i + 2) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth (i + 2) (text @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s (i + 2) (0::int) (n + 1) (text @ ((0::int) # ([] :: int list))))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "Spec", "EqualGapTwoCount", "CharArray.full", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P027_1800D_remove_two_letters_goal_Operations 
+
  assumes proof_of_solver_safety_wit_1: "solver_safety_wit_1"
  and proof_of_solver_safety_wit_2: "solver_safety_wit_2"
  and proof_of_solver_safety_wit_3: "solver_safety_wit_3"
  and proof_of_solver_safety_wit_4: "solver_safety_wit_4"
  and proof_of_solver_safety_wit_5: "solver_safety_wit_5"
  and proof_of_solver_safety_wit_6: "solver_safety_wit_6"
  and proof_of_solver_safety_wit_7: "solver_safety_wit_7"
  and proof_of_solver_safety_wit_8: "solver_safety_wit_8"
  and proof_of_solver_safety_wit_9: "solver_safety_wit_9"
  and proof_of_solver_safety_wit_10: "solver_safety_wit_10"
  and proof_of_solver_safety_wit_11: "solver_safety_wit_11"
  and proof_of_solver_safety_wit_12: "solver_safety_wit_12"
  and proof_of_solver_safety_wit_13: "solver_safety_wit_13"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"

end
