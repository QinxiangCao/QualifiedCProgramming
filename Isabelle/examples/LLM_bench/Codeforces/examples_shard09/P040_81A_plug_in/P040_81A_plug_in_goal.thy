theory P040_81A_plug_in_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P040_81A_plug_in_lib"
begin

named_theorems P040_81A_plug_in_goal_vc_proofs "Primary VC proofs"

locale P040_81A_plug_in_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''top'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.full s n text)
  ** (CharArray.undef_full out (n + 1))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.full s n text)
  ** (CharArray.undef_full out (n + 1))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> top)
  ** (CharArray.full s n text)
  ** (CharArray.full out top stack)
  ** (CharArray.undef_seg out top (n + 1))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> top)
  ** (CharArray.full s n text)
  ** (CharArray.full out top stack)
  ** (CharArray.undef_seg out top (n + 1))) |-- (  \<lceil>((top - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (top - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> top)
  ** (CharArray.full s n text)
  ** (CharArray.full out top stack)
  ** (CharArray.undef_seg out top (n + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) = (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full s n text)
  ** (CharArray.full out top stack)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> top)
  ** (CharArray.undef_seg out top (n + 1))) |-- (  \<lceil>((top - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (top - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) = (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full s n text)
  ** (CharArray.full out top stack)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> top)
  ** (CharArray.undef_seg out top (n + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((top <= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full out (top + 1) (stack @ ((Znth i text 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (top + 1) (n + 1))
  ** (CharArray.full s n text)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> top)) |-- (  \<lceil>((top + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (top + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((top <= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full out (top + 1) (stack @ ((Znth i text 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (top + 1) (n + 1))
  ** (CharArray.full s n text)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> top)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) ~= (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full out (top + 1) (stack @ ((Znth i text 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (top + 1) (n + 1))
  ** (CharArray.full s n text)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> top)) |-- (  \<lceil>((top + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (top + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) ~= (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full out (top + 1) (stack @ ((Znth i text 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (top + 1) (n + 1))
  ** (CharArray.full s n text)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> top)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) = (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full s n text)
  ** (CharArray.full out top stack)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> (top - 1))
  ** (CharArray.undef_seg out top (n + 1))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) = (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full s n text)
  ** (CharArray.full out top stack)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> (top - 1))
  ** (CharArray.undef_seg out top (n + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((top <= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full out (top + 1) (stack @ ((Znth i text 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (top + 1) (n + 1))
  ** (CharArray.full s n text)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> (top + 1))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_15 :: "bool" where
  "solver_safety_wit_15 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((top <= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full out (top + 1) (stack @ ((Znth i text 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (top + 1) (n + 1))
  ** (CharArray.full s n text)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> (top + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16 :: "bool" where
  "solver_safety_wit_16 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) ~= (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full out (top + 1) (stack @ ((Znth i text 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (top + 1) (n + 1))
  ** (CharArray.full s n text)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> (top + 1))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_17 :: "bool" where
  "solver_safety_wit_17 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) ~= (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full out (top + 1) (stack @ ((Znth i text 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (top + 1) (n + 1))
  ** (CharArray.full s n text)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> (top + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_18 :: "bool" where
  "solver_safety_wit_18 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''top'') # INT |-> top)
  ** (CharArray.full s n text)
  ** (CharArray.full out top stack)
  ** (CharArray.undef_seg out top (n + 1))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (n::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      ((  (CharArray.full s n text)
  ** (CharArray.undef_full out (n + 1))) |-- (  EX stack::(int list).
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 = (Zlength stack))\<rceil>\<^sub>p &&
  \<lceil>(Spec (sublist (0::int) (0::int) text :: (int list)) stack)\<rceil>\<^sub>p
  &&  (CharArray.full s n text)
  ** (CharArray.full out (0::int) stack)
  ** (CharArray.undef_seg out (0::int) (n + 1))))))) \<or>
(
(\<forall> (text::(int list)) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> i_id486::int. (((0 <= i_id486) & (i_id486 < n)) \<longrightarrow> ((97 <= (Znth i_id486 text 0)) & ((Znth i_id486 text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec (sublist (0::int) (0::int) text :: (int list)) ([] :: int list))\<rceil>\<^sub>p &&
  \<lceil>(0 = (Zlength ([] :: int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (Spec (sublist (0::int) (0::int) text :: (int list)) ([] :: int list))))"

abbreviation solver_entail_wit_1_split_goal_2 :: "bool" where
  "solver_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (text::(int list)) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (0 = (Zlength ([] :: int list)))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) = (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full s n text)
  ** (CharArray.full out top stack)
  ** (CharArray.undef_seg out top (n + 1))) |-- (  EX stack_2::(int list).
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id490::int. (((0 <= j_id490) & (j_id490 < n)) \<longrightarrow> ((97 <= (Znth j_id490 text 0)) & ((Znth j_id490 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (top - 1))\<rceil>\<^sub>p &&
  \<lceil>((top - 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((top - 1) = (Zlength stack_2))\<rceil>\<^sub>p &&
  \<lceil>(Spec (sublist (0::int) (i + 1) text :: (int list)) stack_2)\<rceil>\<^sub>p
  &&  (CharArray.full s n text)
  ** (CharArray.full out (top - 1) stack_2)
  ** (CharArray.undef_seg out (top - 1) (n + 1))))))) \<or>
(
(\<forall> (text::(int list)) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) = (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j_id491::int. (((0 <= j_id491) & (j_id491 < n)) \<longrightarrow> ((97 <= (Znth j_id491 text 0)) & ((Znth j_id491 text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full out top stack)
  ** (CharArray.undef_seg out top (n + 1))) |-- (  EX stack_2::(int list).
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id492::int. (((0 <= j_id492) & (j_id492 < n)) \<longrightarrow> ((97 <= (Znth j_id492 text 0)) & ((Znth j_id492 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (top - 1))\<rceil>\<^sub>p &&
  \<lceil>((top - 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((top - 1) = (Zlength stack_2))\<rceil>\<^sub>p &&
  \<lceil>(Spec (sublist (0::int) (i + 1) text :: (int list)) stack_2)\<rceil>\<^sub>p
  &&  (CharArray.full out (top - 1) stack_2)
  ** (CharArray.undef_seg out (top - 1) (n + 1)))))))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((top <= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full out (top + 1) (stack @ ((Znth i text 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (top + 1) (n + 1))
  ** (CharArray.full s n text)) |-- (  EX stack_2::(int list).
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id494::int. (((0 <= j_id494) & (j_id494 < n)) \<longrightarrow> ((97 <= (Znth j_id494 text 0)) & ((Znth j_id494 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (top + 1))\<rceil>\<^sub>p &&
  \<lceil>((top + 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((top + 1) = (Zlength stack_2))\<rceil>\<^sub>p &&
  \<lceil>(Spec (sublist (0::int) (i + 1) text :: (int list)) stack_2)\<rceil>\<^sub>p
  &&  (CharArray.full s n text)
  ** (CharArray.full out (top + 1) stack_2)
  ** (CharArray.undef_seg out (top + 1) (n + 1))))))) \<or>
(
(\<forall> (text::(int list)) (n::int) (stack::(int list)) (i::int) (top::int).
      ((top <= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j_id495::int. (((0 <= j_id495) & (j_id495 < n)) \<longrightarrow> ((97 <= (Znth j_id495 text 0)) & ((Znth j_id495 text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec (sublist (0::int) (i + 1) text :: (int list)) (stack @ ((Znth i text 0) # ([] :: int list))))\<rceil>\<^sub>p &&
  \<lceil>((top + 1) = (Zlength (stack @ ((Znth i text 0) # ([] :: int list)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (n::int) (stack::(int list)) (i::int) (top::int).
      ((top <= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      (Spec (sublist (0::int) (i + 1) text :: (int list)) (stack @ ((Znth i text 0) # ([] :: int list))))))"

abbreviation solver_entail_wit_2_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_2_split_goal_2 \<equiv>
    (\<forall> (text::(int list)) (n::int) (stack::(int list)) (i::int) (top::int).
      ((top <= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((top + 1) = (Zlength (stack @ ((Znth i text 0) # ([] :: int list)))))))"

abbreviation solver_entail_wit_2_3 :: "bool" where
  "solver_entail_wit_2_3 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) ~= (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full out (top + 1) (stack @ ((Znth i text 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (top + 1) (n + 1))
  ** (CharArray.full s n text)) |-- (  EX stack_2::(int list).
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id499::int. (((0 <= j_id499) & (j_id499 < n)) \<longrightarrow> ((97 <= (Znth j_id499 text 0)) & ((Znth j_id499 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (top + 1))\<rceil>\<^sub>p &&
  \<lceil>((top + 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((top + 1) = (Zlength stack_2))\<rceil>\<^sub>p &&
  \<lceil>(Spec (sublist (0::int) (i + 1) text :: (int list)) stack_2)\<rceil>\<^sub>p
  &&  (CharArray.full s n text)
  ** (CharArray.full out (top + 1) stack_2)
  ** (CharArray.undef_seg out (top + 1) (n + 1))))))) \<or>
(
(\<forall> (text::(int list)) (n::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) ~= (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j_id500::int. (((0 <= j_id500) & (j_id500 < n)) \<longrightarrow> ((97 <= (Znth j_id500 text 0)) & ((Znth j_id500 text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec (sublist (0::int) (i + 1) text :: (int list)) (stack @ ((Znth i text 0) # ([] :: int list))))\<rceil>\<^sub>p &&
  \<lceil>((top + 1) = (Zlength (stack @ ((Znth i text 0) # ([] :: int list)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_3_split_goal_1 :: "bool" where
  "solver_entail_wit_2_3_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (n::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) ~= (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      (Spec (sublist (0::int) (i + 1) text :: (int list)) (stack @ ((Znth i text 0) # ([] :: int list))))))"

abbreviation solver_entail_wit_2_3_split_goal_2 :: "bool" where
  "solver_entail_wit_2_3_split_goal_2 \<equiv>
    (\<forall> (text::(int list)) (n::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) ~= (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((top + 1) = (Zlength (stack @ ((Znth i text 0) # ([] :: int list)))))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full out (top + 1) (stack @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (top + 1) (n + 1))
  ** (CharArray.full s n text)) |-- (  EX out_spec::(int list).
  \<lceil>(Spec text out_spec)\<rceil>\<^sub>p &&
  \<lceil>(top = (Zlength out_spec))\<rceil>\<^sub>p
  &&  (CharArray.full s n text)
  ** (CharArray.full out ((Zlength out_spec) + 1) (out_spec @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength out_spec) + 1) (n + 1))))))) \<or>
(
(\<forall> (text::(int list)) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j_id504::int. (((0 <= j_id504) & (j_id504 < n)) \<longrightarrow> ((97 <= (Znth j_id504 text 0)) & ((Znth j_id504 text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full out (top + 1) (stack @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (top + 1) (n + 1))) |-- (  EX out_spec::(int list).
  \<lceil>(Spec text out_spec)\<rceil>\<^sub>p &&
  \<lceil>(top = (Zlength out_spec))\<rceil>\<^sub>p
  &&  (CharArray.full out ((Zlength out_spec) + 1) (out_spec @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength out_spec) + 1) (n + 1)))))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full s n text)
  ** (CharArray.full out top stack)
  ** (CharArray.undef_seg out top (n + 1))) |-- (  \<lceil>(top > 0)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id506::int. (((0 <= j_id506) & (j_id506 < n)) \<longrightarrow> ((97 <= (Znth j_id506 text 0)) & ((Znth j_id506 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= top)\<rceil>\<^sub>p &&
  \<lceil>(top <= i)\<rceil>\<^sub>p &&
  \<lceil>(top = (Zlength stack))\<rceil>\<^sub>p &&
  \<lceil>(Spec (sublist (0::int) i text :: (int list)) stack)\<rceil>\<^sub>p
  &&  (store_char (out + ((top - 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth (top - 1) stack 0))
  ** (CharArray.missing_i out (top - 1) (0::int) top stack)
  ** (CharArray.full s n text)
  ** (CharArray.undef_seg out top (n + 1))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full out top stack)
  ** (CharArray.full s n text)
  ** (CharArray.undef_seg out top (n + 1))) |-- (  \<lceil>(top > 0)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id508::int. (((0 <= j_id508) & (j_id508 < n)) \<longrightarrow> ((97 <= (Znth j_id508 text 0)) & ((Znth j_id508 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= top)\<rceil>\<^sub>p &&
  \<lceil>(top <= i)\<rceil>\<^sub>p &&
  \<lceil>(top = (Zlength stack))\<rceil>\<^sub>p &&
  \<lceil>(Spec (sublist (0::int) i text :: (int list)) stack)\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i text 0))
  ** (CharArray.missing_i s i (0::int) n text)
  ** (CharArray.full out top stack)
  ** (CharArray.undef_seg out top (n + 1))))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((top <= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full s n text)
  ** (CharArray.full out top stack)
  ** (CharArray.undef_seg out top (n + 1))) |-- (  \<lceil>(top <= 0)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id510::int. (((0 <= j_id510) & (j_id510 < n)) \<longrightarrow> ((97 <= (Znth j_id510 text 0)) & ((Znth j_id510 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= top)\<rceil>\<^sub>p &&
  \<lceil>(top <= i)\<rceil>\<^sub>p &&
  \<lceil>(top = (Zlength stack))\<rceil>\<^sub>p &&
  \<lceil>(Spec (sublist (0::int) i text :: (int list)) stack)\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i text 0))
  ** (CharArray.missing_i s i (0::int) n text)
  ** (CharArray.full out top stack)
  ** (CharArray.undef_seg out top (n + 1))))))"

abbreviation solver_partial_solve_wit_4 :: "bool" where
  "solver_partial_solve_wit_4 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((top <= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full s n text)
  ** (CharArray.full out top stack)
  ** (CharArray.undef_seg out top (n + 1))) |-- (  \<lceil>(top <= 0)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id512::int. (((0 <= j_id512) & (j_id512 < n)) \<longrightarrow> ((97 <= (Znth j_id512 text 0)) & ((Znth j_id512 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= top)\<rceil>\<^sub>p &&
  \<lceil>(top <= i)\<rceil>\<^sub>p &&
  \<lceil>(top = (Zlength stack))\<rceil>\<^sub>p &&
  \<lceil>(Spec (sublist (0::int) i text :: (int list)) stack)\<rceil>\<^sub>p
  &&  (undef_store_char (out + (top * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (top + 1) (n + 1))
  ** (CharArray.full s n text)
  ** (CharArray.full out top stack)))))"

abbreviation solver_partial_solve_wit_5 :: "bool" where
  "solver_partial_solve_wit_5 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) ~= (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full s n text)
  ** (CharArray.full out top stack)
  ** (CharArray.undef_seg out top (n + 1))) |-- (  \<lceil>((Znth (top - 1) stack 0) ~= (Znth i text 0))\<rceil>\<^sub>p &&
  \<lceil>(top > 0)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id514::int. (((0 <= j_id514) & (j_id514 < n)) \<longrightarrow> ((97 <= (Znth j_id514 text 0)) & ((Znth j_id514 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= top)\<rceil>\<^sub>p &&
  \<lceil>(top <= i)\<rceil>\<^sub>p &&
  \<lceil>(top = (Zlength stack))\<rceil>\<^sub>p &&
  \<lceil>(Spec (sublist (0::int) i text :: (int list)) stack)\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i text 0))
  ** (CharArray.missing_i s i (0::int) n text)
  ** (CharArray.full out top stack)
  ** (CharArray.undef_seg out top (n + 1))))))"

abbreviation solver_partial_solve_wit_6 :: "bool" where
  "solver_partial_solve_wit_6 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      (((Znth (top - 1) stack 0) ~= (Znth i text 0)) \<longrightarrow>
      (top > 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full s n text)
  ** (CharArray.full out top stack)
  ** (CharArray.undef_seg out top (n + 1))) |-- (  \<lceil>((Znth (top - 1) stack 0) ~= (Znth i text 0))\<rceil>\<^sub>p &&
  \<lceil>(top > 0)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id516::int. (((0 <= j_id516) & (j_id516 < n)) \<longrightarrow> ((97 <= (Znth j_id516 text 0)) & ((Znth j_id516 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= top)\<rceil>\<^sub>p &&
  \<lceil>(top <= i)\<rceil>\<^sub>p &&
  \<lceil>(top = (Zlength stack))\<rceil>\<^sub>p &&
  \<lceil>(Spec (sublist (0::int) i text :: (int list)) stack)\<rceil>\<^sub>p
  &&  (undef_store_char (out + (top * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (top + 1) (n + 1))
  ** (CharArray.full s n text)
  ** (CharArray.full out top stack)))))"

abbreviation solver_partial_solve_wit_7 :: "bool" where
  "solver_partial_solve_wit_7 \<equiv>
    (\<forall> (text::(int list)) (s::int) (n::int) (out::int) (stack::(int list)) (i::int) (top::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength text)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < n)) \<longrightarrow> ((97 <= (Znth j text 0)) & ((Znth j text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= top) \<longrightarrow>
      (top <= i) \<longrightarrow>
      (top = (Zlength stack)) \<longrightarrow>
      (Spec (sublist (0::int) i text :: (int list)) stack) \<longrightarrow>
      ((  (CharArray.full s n text)
  ** (CharArray.full out top stack)
  ** (CharArray.undef_seg out top (n + 1))) |-- (  \<lceil>(i >= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id518::int. (((0 <= j_id518) & (j_id518 < n)) \<longrightarrow> ((97 <= (Znth j_id518 text 0)) & ((Znth j_id518 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= top)\<rceil>\<^sub>p &&
  \<lceil>(top <= i)\<rceil>\<^sub>p &&
  \<lceil>(top = (Zlength stack))\<rceil>\<^sub>p &&
  \<lceil>(Spec (sublist (0::int) i text :: (int list)) stack)\<rceil>\<^sub>p
  &&  (undef_store_char (out + (top * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (top + 1) (n + 1))
  ** (CharArray.full s n text)
  ** (CharArray.full out top stack)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "CharArray.undef_seg", "sublist", "Spec", "CharArray.undef_full", "CharArray.full", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P040_81A_plug_in_goal_Operations 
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
  and proof_of_solver_safety_wit_14: "solver_safety_wit_14"
  and proof_of_solver_safety_wit_15: "solver_safety_wit_15"
  and proof_of_solver_safety_wit_16: "solver_safety_wit_16"
  and proof_of_solver_safety_wit_17: "solver_safety_wit_17"
  and proof_of_solver_safety_wit_18: "solver_safety_wit_18"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_entail_wit_2_3: "solver_entail_wit_2_3"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"
  and proof_of_solver_partial_solve_wit_4: "solver_partial_solve_wit_4"
  and proof_of_solver_partial_solve_wit_5: "solver_partial_solve_wit_5"
  and proof_of_solver_partial_solve_wit_6: "solver_partial_solve_wit_6"
  and proof_of_solver_partial_solve_wit_7: "solver_partial_solve_wit_7"

end
