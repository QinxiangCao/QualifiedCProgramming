theory P020_1994B_fun_game_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_string.Stdlib_StringLib" "P020_1994B_fun_game_lib" "Strategy_string.string_strategy_goal" "P020_1994B_fun_game_c_program"
begin

named_theorems P020_1994B_fun_game_goal_vc_proofs "Primary VC proofs"

locale P020_1994B_fun_game_goal_Operations = QCP32BE_Operations  + CEnv P020_1994B_fun_game_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> P020_1994B_fun_game_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int).
      ((n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength source))) \<longrightarrow> (((Znth i source 0) = 48) | ((Znth i source 0) = 49)))) \<longrightarrow>
      (\<forall> i_id666::int. (((0 <= i_id666) & (i_id666 < (Zlength target))) \<longrightarrow> (((Znth i_id666 target 0) = 48) | ((Znth i_id666 target 0) = 49)))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |-> t)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id668::int. (((0 <= k_id668) & (k_id668 < (Zlength target))) \<longrightarrow> (((Znth k_id668 target 0) = 48) | ((Znth k_id668 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id669::int. (((0 <= k_id669) & (k_id669 < i)) \<longrightarrow> ((Znth k_id669 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |-> t)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(48 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 48)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      (((Znth i (source @ ((0::int) # ([] :: int list))) 0) = 48) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id671::int. (((0 <= k_id671) & (k_id671 < (Zlength target))) \<longrightarrow> (((Znth k_id671 target 0) = 48) | ((Znth k_id671 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id672::int. (((0 <= k_id672) & (k_id672 < i)) \<longrightarrow> ((Znth k_id672 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |-> t)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      (((Znth i (source @ ((0::int) # ([] :: int list))) 0) = 48) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id674::int. (((0 <= k_id674) & (k_id674 < (Zlength target))) \<longrightarrow> (((Znth k_id674 target 0) = 48) | ((Znth k_id674 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id675::int. (((0 <= k_id675) & (k_id675 < i)) \<longrightarrow> ((Znth k_id675 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |-> t)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id677::int. (((0 <= k_id677) & (k_id677 < (Zlength target))) \<longrightarrow> (((Znth k_id677 target 0) = 48) | ((Znth k_id677 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id678::int. (((0 <= k_id678) & (k_id678 < i)) \<longrightarrow> ((Znth k_id678 source 0) = 48))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |-> t)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      ((Znth i (source @ ((0::int) # ([] :: int list))) 0) ~= 48) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id680::int. (((0 <= k_id680) & (k_id680 < (Zlength target))) \<longrightarrow> (((Znth k_id680 target 0) = 48) | ((Znth k_id680 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id681::int. (((0 <= k_id681) & (k_id681 < i)) \<longrightarrow> ((Znth k_id681 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |-> t)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (retval::int).
      ((strncmp_result source target n retval) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id683::int. (((0 <= k_id683) & (k_id683 < (Zlength target))) \<longrightarrow> (((Znth k_id683 target 0) = 48) | ((Znth k_id683 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id684::int. (((0 <= k_id684) & (k_id684 < n)) \<longrightarrow> ((Znth k_id684 source 0) = 48))) \<longrightarrow>
      (valid_string source) \<longrightarrow>
      (valid_string target) \<longrightarrow>
      ((string_length source :: int) = n) \<longrightarrow>
      ((string_length target :: int) = n) \<longrightarrow>
      ((  (store_string s source)
  ** (store_string t target)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |-> t)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (source @ ((0::int) # ([] :: int list))) 0) ~= 48) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id686::int. (((0 <= k_id686) & (k_id686 < (Zlength target))) \<longrightarrow> (((Znth k_id686 target 0) = 48) | ((Znth k_id686 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id687::int. (((0 <= k_id687) & (k_id687 < i)) \<longrightarrow> ((Znth k_id687 source 0) = 48))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |-> t)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (j::int).
      ((j < i) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id689::int. (((0 <= k_id689) & (k_id689 < (Zlength target))) \<longrightarrow> (((Znth k_id689 target 0) = 48) | ((Znth k_id689 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id690::int. (((0 <= k_id690) & (k_id690 < i)) \<longrightarrow> ((Znth k_id690 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id691::int. (((0 <= k_id691) & (k_id691 < j)) \<longrightarrow> ((Znth k_id691 target 0) = 48))) \<longrightarrow>
      ((  (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |-> t)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(48 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 48)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (j::int).
      (((Znth j (target @ ((0::int) # ([] :: int list))) 0) ~= 48) \<longrightarrow>
      (j < i) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id693::int. (((0 <= k_id693) & (k_id693 < (Zlength target))) \<longrightarrow> (((Znth k_id693 target 0) = 48) | ((Znth k_id693 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id694::int. (((0 <= k_id694) & (k_id694 < i)) \<longrightarrow> ((Znth k_id694 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id695::int. (((0 <= k_id695) & (k_id695 < j)) \<longrightarrow> ((Znth k_id695 target 0) = 48))) \<longrightarrow>
      ((  (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |-> t)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (j::int).
      ((j >= i) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id697::int. (((0 <= k_id697) & (k_id697 < (Zlength target))) \<longrightarrow> (((Znth k_id697 target 0) = 48) | ((Znth k_id697 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id698::int. (((0 <= k_id698) & (k_id698 < i)) \<longrightarrow> ((Znth k_id698 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id699::int. (((0 <= k_id699) & (k_id699 < j)) \<longrightarrow> ((Znth k_id699 target 0) = 48))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |-> t)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (j::int).
      (((Znth j (target @ ((0::int) # ([] :: int list))) 0) = 48) \<longrightarrow>
      (j < i) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id701::int. (((0 <= k_id701) & (k_id701 < (Zlength target))) \<longrightarrow> (((Znth k_id701 target 0) = 48) | ((Znth k_id701 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id702::int. (((0 <= k_id702) & (k_id702 < i)) \<longrightarrow> ((Znth k_id702 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id703::int. (((0 <= k_id703) & (k_id703 < j)) \<longrightarrow> ((Znth k_id703 target 0) = 48))) \<longrightarrow>
      ((  (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |-> t)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (j::int).
      (((Znth j (target @ ((0::int) # ([] :: int list))) 0) = 48) \<longrightarrow>
      (j < i) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id705::int. (((0 <= k_id705) & (k_id705 < (Zlength target))) \<longrightarrow> (((Znth k_id705 target 0) = 48) | ((Znth k_id705 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id706::int. (((0 <= k_id706) & (k_id706 < i)) \<longrightarrow> ((Znth k_id706 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id707::int. (((0 <= k_id707) & (k_id707 < j)) \<longrightarrow> ((Znth k_id707 target 0) = 48))) \<longrightarrow>
      ((  (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''t'') # PTR |-> t)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int).
      ((n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength source))) \<longrightarrow> (((Znth i source 0) = 48) | ((Znth i source 0) = 49)))) \<longrightarrow>
      (\<forall> i_id709::int. (((0 <= i_id709) & (i_id709 < (Zlength target))) \<longrightarrow> (((Znth i_id709 target 0) = 48) | ((Znth i_id709 target 0) = 49)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(n = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength target))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>((Zlength source) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength target) = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id711::int. (((0 <= k_id711) & (k_id711 < (Zlength target))) \<longrightarrow> (((Znth k_id711 target 0) = 48) | ((Znth k_id711 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id712::int. (((0 <= k_id712) & (k_id712 < 0)) \<longrightarrow> ((Znth k_id712 source 0) = 48)))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))))))) \<or>
(
(\<forall> (source::(int list)) (target::(int list)) (n::int).
      ((n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> i_id713::int. (((0 <= i_id713) & (i_id713 < (Zlength source))) \<longrightarrow> (((Znth i_id713 source 0) = 48) | ((Znth i_id713 source 0) = 49)))) \<longrightarrow>
      (\<forall> i_id714::int. (((0 <= i_id714) & (i_id714 < (Zlength target))) \<longrightarrow> (((Znth i_id714 target 0) = 48) | ((Znth i_id714 target 0) = 49)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id715::int. (((0 <= k_id715) & (k_id715 < 0)) \<longrightarrow> ((Znth k_id715 source 0) = 48)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (n::int).
      ((n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength source))) \<longrightarrow> (((Znth i source 0) = 48) | ((Znth i source 0) = 49)))) \<longrightarrow>
      (\<forall> i_id717::int. (((0 <= i_id717) & (i_id717 < (Zlength target))) \<longrightarrow> (((Znth i_id717 target 0) = 48) | ((Znth i_id717 target 0) = 49)))) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k source 0) = 48)))))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      (((Znth i (source @ ((0::int) # ([] :: int list))) 0) = 48) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id720::int. (((0 <= k_id720) & (k_id720 < (Zlength target))) \<longrightarrow> (((Znth k_id720 target 0) = 48) | ((Znth k_id720 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id721::int. (((0 <= k_id721) & (k_id721 < i)) \<longrightarrow> ((Znth k_id721 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(n = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength target))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>((Zlength source) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength target) = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id722::int. (((0 <= k_id722) & (k_id722 < (Zlength source))) \<longrightarrow> (((Znth k_id722 source 0) = 48) | ((Znth k_id722 source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id723::int. (((0 <= k_id723) & (k_id723 < (Zlength target))) \<longrightarrow> (((Znth k_id723 target 0) = 48) | ((Znth k_id723 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id724::int. (((0 <= k_id724) & (k_id724 < (i + 1))) \<longrightarrow> ((Znth k_id724 source 0) = 48)))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))))))) \<or>
(
(\<forall> (source::(int list)) (target::(int list)) (n::int) (i::int).
      (((Znth i (source @ ((0::int) # ([] :: int list))) 0) = 48) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k_id725::int. (((0 <= k_id725) & (k_id725 < (Zlength source))) \<longrightarrow> (((Znth k_id725 source 0) = 48) | ((Znth k_id725 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id726::int. (((0 <= k_id726) & (k_id726 < (Zlength target))) \<longrightarrow> (((Znth k_id726 target 0) = 48) | ((Znth k_id726 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id727::int. (((0 <= k_id727) & (k_id727 < i)) \<longrightarrow> ((Znth k_id727 source 0) = 48))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id728::int. (((0 <= k_id728) & (k_id728 < (i + 1))) \<longrightarrow> ((Znth k_id728 source 0) = 48)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (n::int) (i::int).
      (((Znth i (source @ ((0::int) # ([] :: int list))) 0) = 48) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id730::int. (((0 <= k_id730) & (k_id730 < (Zlength target))) \<longrightarrow> (((Znth k_id730 target 0) = 48) | ((Znth k_id730 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id731::int. (((0 <= k_id731) & (k_id731 < i)) \<longrightarrow> ((Znth k_id731 source 0) = 48))) \<longrightarrow>
      (\<forall> k_id732::int. (((0 <= k_id732) & (k_id732 < (i + 1))) \<longrightarrow> ((Znth k_id732 source 0) = 48)))))"

abbreviation solver_entail_wit_3 :: "bool" where
  "solver_entail_wit_3 \<equiv>
    (
(\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id734::int. (((0 <= k_id734) & (k_id734 < (Zlength target))) \<longrightarrow> (((Znth k_id734 target 0) = 48) | ((Znth k_id734 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id735::int. (((0 <= k_id735) & (k_id735 < i)) \<longrightarrow> ((Znth k_id735 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(n = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength target))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>((Zlength source) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength target) = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id736::int. (((0 <= k_id736) & (k_id736 < (Zlength source))) \<longrightarrow> (((Znth k_id736 source 0) = 48) | ((Znth k_id736 source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id737::int. (((0 <= k_id737) & (k_id737 < (Zlength target))) \<longrightarrow> (((Znth k_id737 target 0) = 48) | ((Znth k_id737 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(i = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id738::int. (((0 <= k_id738) & (k_id738 < n)) \<longrightarrow> ((Znth k_id738 source 0) = 48)))\<rceil>\<^sub>p &&
  \<lceil>(valid_string source)\<rceil>\<^sub>p &&
  \<lceil>(valid_string target)\<rceil>\<^sub>p &&
  \<lceil>((string_length source :: int) = n)\<rceil>\<^sub>p &&
  \<lceil>((string_length target :: int) = n)\<rceil>\<^sub>p
  &&  (store_string s source)
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (store_string t target)
  ** (CharArray.undef_seg t (n + 1) (200005::int))))))) \<or>
(
(\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k_id739::int. (((0 <= k_id739) & (k_id739 < (Zlength source))) \<longrightarrow> (((Znth k_id739 source 0) = 48) | ((Znth k_id739 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id740::int. (((0 <= k_id740) & (k_id740 < (Zlength target))) \<longrightarrow> (((Znth k_id740 target 0) = 48) | ((Znth k_id740 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id741::int. (((0 <= k_id741) & (k_id741 < i)) \<longrightarrow> ((Znth k_id741 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((string_length target :: int) = n)\<rceil>\<^sub>p &&
  \<lceil>((string_length source :: int) = n)\<rceil>\<^sub>p &&
  \<lceil>(valid_string target)\<rceil>\<^sub>p &&
  \<lceil>(valid_string source)\<rceil>\<^sub>p
  &&  (CharArray.full t ((string_length target :: int) + 1) (c_string target :: (int list)))
  ** (CharArray.full s ((string_length source :: int) + 1) (c_string source :: (int list))))))))"

abbreviation solver_entail_wit_3_split_goal_1 :: "bool" where
  "solver_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id743::int. (((0 <= k_id743) & (k_id743 < (Zlength target))) \<longrightarrow> (((Znth k_id743 target 0) = 48) | ((Znth k_id743 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id744::int. (((0 <= k_id744) & (k_id744 < i)) \<longrightarrow> ((Znth k_id744 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((string_length target :: int) = n)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_3_split_goal_2 :: "bool" where
  "solver_entail_wit_3_split_goal_2 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id746::int. (((0 <= k_id746) & (k_id746 < (Zlength target))) \<longrightarrow> (((Znth k_id746 target 0) = 48) | ((Znth k_id746 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id747::int. (((0 <= k_id747) & (k_id747 < i)) \<longrightarrow> ((Znth k_id747 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((string_length source :: int) = n)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_3_split_goal_3 :: "bool" where
  "solver_entail_wit_3_split_goal_3 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id749::int. (((0 <= k_id749) & (k_id749 < (Zlength target))) \<longrightarrow> (((Znth k_id749 target 0) = 48) | ((Znth k_id749 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id750::int. (((0 <= k_id750) & (k_id750 < i)) \<longrightarrow> ((Znth k_id750 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(valid_string target)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_3_split_goal_4 :: "bool" where
  "solver_entail_wit_3_split_goal_4 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id752::int. (((0 <= k_id752) & (k_id752 < (Zlength target))) \<longrightarrow> (((Znth k_id752 target 0) = 48) | ((Znth k_id752 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id753::int. (((0 <= k_id753) & (k_id753 < i)) \<longrightarrow> ((Znth k_id753 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(valid_string source)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_3_split_goal_spatial :: "bool" where
  "solver_entail_wit_3_split_goal_spatial \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id755::int. (((0 <= k_id755) & (k_id755 < (Zlength target))) \<longrightarrow> (((Znth k_id755 target 0) = 48) | ((Znth k_id755 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id756::int. (((0 <= k_id756) & (k_id756 < i)) \<longrightarrow> ((Znth k_id756 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))) |-- (  (CharArray.full t ((string_length target :: int) + 1) (c_string target :: (int list)))
  ** (CharArray.full s ((string_length source :: int) + 1) (c_string source :: (int list)))))))"

abbreviation solver_entail_wit_4 :: "bool" where
  "solver_entail_wit_4 \<equiv>
    (
(\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (source @ ((0::int) # ([] :: int list))) 0) ~= 48) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id758::int. (((0 <= k_id758) & (k_id758 < (Zlength target))) \<longrightarrow> (((Znth k_id758 target 0) = 48) | ((Znth k_id758 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id759::int. (((0 <= k_id759) & (k_id759 < i)) \<longrightarrow> ((Znth k_id759 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(n = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength target))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>((Zlength source) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength target) = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id760::int. (((0 <= k_id760) & (k_id760 < (Zlength source))) \<longrightarrow> (((Znth k_id760 source 0) = 48) | ((Znth k_id760 source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id761::int. (((0 <= k_id761) & (k_id761 < (Zlength target))) \<longrightarrow> (((Znth k_id761 target 0) = 48) | ((Znth k_id761 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth i source 0) = 49)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id762::int. (((0 <= k_id762) & (k_id762 < i)) \<longrightarrow> ((Znth k_id762 source 0) = 48)))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id763::int. (((0 <= k_id763) & (k_id763 < 0)) \<longrightarrow> ((Znth k_id763 target 0) = 48)))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))))))) \<or>
(
(\<forall> (source::(int list)) (target::(int list)) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (source @ ((0::int) # ([] :: int list))) 0) ~= 48) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k_id764::int. (((0 <= k_id764) & (k_id764 < (Zlength source))) \<longrightarrow> (((Znth k_id764 source 0) = 48) | ((Znth k_id764 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id765::int. (((0 <= k_id765) & (k_id765 < (Zlength target))) \<longrightarrow> (((Znth k_id765 target 0) = 48) | ((Znth k_id765 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id766::int. (((0 <= k_id766) & (k_id766 < i)) \<longrightarrow> ((Znth k_id766 source 0) = 48))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id767::int. (((0 <= k_id767) & (k_id767 < 0)) \<longrightarrow> ((Znth k_id767 target 0) = 48)))\<rceil>\<^sub>p &&
  \<lceil>((Znth i source 0) = 49)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_split_goal_1 :: "bool" where
  "solver_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (source @ ((0::int) # ([] :: int list))) 0) ~= 48) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id769::int. (((0 <= k_id769) & (k_id769 < (Zlength target))) \<longrightarrow> (((Znth k_id769 target 0) = 48) | ((Znth k_id769 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id770::int. (((0 <= k_id770) & (k_id770 < i)) \<longrightarrow> ((Znth k_id770 source 0) = 48))) \<longrightarrow>
      (\<forall> k_id771::int. (((0 <= k_id771) & (k_id771 < 0)) \<longrightarrow> ((Znth k_id771 target 0) = 48)))))"

abbreviation solver_entail_wit_4_split_goal_2 :: "bool" where
  "solver_entail_wit_4_split_goal_2 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (source @ ((0::int) # ([] :: int list))) 0) ~= 48) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id773::int. (((0 <= k_id773) & (k_id773 < (Zlength target))) \<longrightarrow> (((Znth k_id773 target 0) = 48) | ((Znth k_id773 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id774::int. (((0 <= k_id774) & (k_id774 < i)) \<longrightarrow> ((Znth k_id774 source 0) = 48))) \<longrightarrow>
      ((Znth i source 0) = 49)))"

abbreviation solver_entail_wit_5 :: "bool" where
  "solver_entail_wit_5 \<equiv>
    (
(\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (j::int).
      (((Znth j (target @ ((0::int) # ([] :: int list))) 0) = 48) \<longrightarrow>
      (j < i) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id776::int. (((0 <= k_id776) & (k_id776 < (Zlength target))) \<longrightarrow> (((Znth k_id776 target 0) = 48) | ((Znth k_id776 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id777::int. (((0 <= k_id777) & (k_id777 < i)) \<longrightarrow> ((Znth k_id777 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id778::int. (((0 <= k_id778) & (k_id778 < j)) \<longrightarrow> ((Znth k_id778 target 0) = 48))) \<longrightarrow>
      ((  (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(n = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength target))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>((Zlength source) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength target) = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id779::int. (((0 <= k_id779) & (k_id779 < (Zlength source))) \<longrightarrow> (((Znth k_id779 source 0) = 48) | ((Znth k_id779 source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id780::int. (((0 <= k_id780) & (k_id780 < (Zlength target))) \<longrightarrow> (((Znth k_id780 target 0) = 48) | ((Znth k_id780 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth i source 0) = 49)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id781::int. (((0 <= k_id781) & (k_id781 < i)) \<longrightarrow> ((Znth k_id781 source 0) = 48)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id782::int. (((0 <= k_id782) & (k_id782 < (j + 1))) \<longrightarrow> ((Znth k_id782 target 0) = 48)))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))))))) \<or>
(
(\<forall> (source::(int list)) (target::(int list)) (n::int) (i::int) (j::int).
      (((Znth j (target @ ((0::int) # ([] :: int list))) 0) = 48) \<longrightarrow>
      (j < i) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k_id783::int. (((0 <= k_id783) & (k_id783 < (Zlength source))) \<longrightarrow> (((Znth k_id783 source 0) = 48) | ((Znth k_id783 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id784::int. (((0 <= k_id784) & (k_id784 < (Zlength target))) \<longrightarrow> (((Znth k_id784 target 0) = 48) | ((Znth k_id784 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id785::int. (((0 <= k_id785) & (k_id785 < i)) \<longrightarrow> ((Znth k_id785 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id786::int. (((0 <= k_id786) & (k_id786 < j)) \<longrightarrow> ((Znth k_id786 target 0) = 48))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id787::int. (((0 <= k_id787) & (k_id787 < (j + 1))) \<longrightarrow> ((Znth k_id787 target 0) = 48)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_5_split_goal_1 :: "bool" where
  "solver_entail_wit_5_split_goal_1 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (n::int) (i::int) (j::int).
      (((Znth j (target @ ((0::int) # ([] :: int list))) 0) = 48) \<longrightarrow>
      (j < i) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id789::int. (((0 <= k_id789) & (k_id789 < (Zlength target))) \<longrightarrow> (((Znth k_id789 target 0) = 48) | ((Znth k_id789 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id790::int. (((0 <= k_id790) & (k_id790 < i)) \<longrightarrow> ((Znth k_id790 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id791::int. (((0 <= k_id791) & (k_id791 < j)) \<longrightarrow> ((Znth k_id791 target 0) = 48))) \<longrightarrow>
      (\<forall> k_id792::int. (((0 <= k_id792) & (k_id792 < (j + 1))) \<longrightarrow> ((Znth k_id792 target 0) = 48)))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (j::int).
      ((j >= i) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id794::int. (((0 <= k_id794) & (k_id794 < (Zlength target))) \<longrightarrow> (((Znth k_id794 target 0) = 48) | ((Znth k_id794 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id795::int. (((0 <= k_id795) & (k_id795 < i)) \<longrightarrow> ((Znth k_id795 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id796::int. (((0 <= k_id796) & (k_id796 < j)) \<longrightarrow> ((Znth k_id796 target 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(Spec source target (1::int))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))))))) \<or>
(
(\<forall> (source::(int list)) (target::(int list)) (n::int) (i::int) (j::int).
      ((j >= i) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k_id797::int. (((0 <= k_id797) & (k_id797 < (Zlength source))) \<longrightarrow> (((Znth k_id797 source 0) = 48) | ((Znth k_id797 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id798::int. (((0 <= k_id798) & (k_id798 < (Zlength target))) \<longrightarrow> (((Znth k_id798 target 0) = 48) | ((Znth k_id798 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id799::int. (((0 <= k_id799) & (k_id799 < i)) \<longrightarrow> ((Znth k_id799 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id800::int. (((0 <= k_id800) & (k_id800 < j)) \<longrightarrow> ((Znth k_id800 target 0) = 48))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec source target (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (n::int) (i::int) (j::int).
      ((j >= i) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id802::int. (((0 <= k_id802) & (k_id802 < (Zlength target))) \<longrightarrow> (((Znth k_id802 target 0) = 48) | ((Znth k_id802 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id803::int. (((0 <= k_id803) & (k_id803 < i)) \<longrightarrow> ((Znth k_id803 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id804::int. (((0 <= k_id804) & (k_id804 < j)) \<longrightarrow> ((Znth k_id804 target 0) = 48))) \<longrightarrow>
      (Spec source target (1::int))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (j::int).
      (((Znth j (target @ ((0::int) # ([] :: int list))) 0) ~= 48) \<longrightarrow>
      (j < i) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id806::int. (((0 <= k_id806) & (k_id806 < (Zlength target))) \<longrightarrow> (((Znth k_id806 target 0) = 48) | ((Znth k_id806 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id807::int. (((0 <= k_id807) & (k_id807 < i)) \<longrightarrow> ((Znth k_id807 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id808::int. (((0 <= k_id808) & (k_id808 < j)) \<longrightarrow> ((Znth k_id808 target 0) = 48))) \<longrightarrow>
      ((  (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(Spec source target (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))))))) \<or>
(
(\<forall> (source::(int list)) (target::(int list)) (n::int) (i::int) (j::int).
      (((Znth j (target @ ((0::int) # ([] :: int list))) 0) ~= 48) \<longrightarrow>
      (j < i) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k_id809::int. (((0 <= k_id809) & (k_id809 < (Zlength source))) \<longrightarrow> (((Znth k_id809 source 0) = 48) | ((Znth k_id809 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id810::int. (((0 <= k_id810) & (k_id810 < (Zlength target))) \<longrightarrow> (((Znth k_id810 target 0) = 48) | ((Znth k_id810 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id811::int. (((0 <= k_id811) & (k_id811 < i)) \<longrightarrow> ((Znth k_id811 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id812::int. (((0 <= k_id812) & (k_id812 < j)) \<longrightarrow> ((Znth k_id812 target 0) = 48))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec source target (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (n::int) (i::int) (j::int).
      (((Znth j (target @ ((0::int) # ([] :: int list))) 0) ~= 48) \<longrightarrow>
      (j < i) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id814::int. (((0 <= k_id814) & (k_id814 < (Zlength target))) \<longrightarrow> (((Znth k_id814 target 0) = 48) | ((Znth k_id814 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id815::int. (((0 <= k_id815) & (k_id815 < i)) \<longrightarrow> ((Znth k_id815 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id816::int. (((0 <= k_id816) & (k_id816 < j)) \<longrightarrow> ((Znth k_id816 target 0) = 48))) \<longrightarrow>
      (Spec source target (0::int))))"

abbreviation solver_return_wit_3 :: "bool" where
  "solver_return_wit_3 \<equiv>
    (
(\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (strncmp_result source target n retval) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id818::int. (((0 <= k_id818) & (k_id818 < (Zlength target))) \<longrightarrow> (((Znth k_id818 target 0) = 48) | ((Znth k_id818 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id819::int. (((0 <= k_id819) & (k_id819 < n)) \<longrightarrow> ((Znth k_id819 source 0) = 48))) \<longrightarrow>
      (valid_string source) \<longrightarrow>
      (valid_string target) \<longrightarrow>
      ((string_length source :: int) = n) \<longrightarrow>
      ((string_length target :: int) = n) \<longrightarrow>
      ((  (store_string s source)
  ** (store_string t target)
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(Spec source target (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))))))) \<or>
(
(\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (strncmp_result source target n retval) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k_id820::int. (((0 <= k_id820) & (k_id820 < (Zlength source))) \<longrightarrow> (((Znth k_id820 source 0) = 48) | ((Znth k_id820 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id821::int. (((0 <= k_id821) & (k_id821 < (Zlength target))) \<longrightarrow> (((Znth k_id821 target 0) = 48) | ((Znth k_id821 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id822::int. (((0 <= k_id822) & (k_id822 < n)) \<longrightarrow> ((Znth k_id822 source 0) = 48))) \<longrightarrow>
      (valid_string source) \<longrightarrow>
      (valid_string target) \<longrightarrow>
      ((string_length source :: int) = n) \<longrightarrow>
      ((string_length target :: int) = n) \<longrightarrow>
      ((  (CharArray.full t ((string_length target :: int) + 1) (c_string target :: (int list)))
  ** (CharArray.full s ((string_length source :: int) + 1) (c_string source :: (int list)))) |-- (  \<lceil>(Spec source target (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list)))))))))"

abbreviation solver_return_wit_3_split_goal_1 :: "bool" where
  "solver_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (strncmp_result source target n retval) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id824::int. (((0 <= k_id824) & (k_id824 < (Zlength target))) \<longrightarrow> (((Znth k_id824 target 0) = 48) | ((Znth k_id824 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id825::int. (((0 <= k_id825) & (k_id825 < n)) \<longrightarrow> ((Znth k_id825 source 0) = 48))) \<longrightarrow>
      (valid_string source) \<longrightarrow>
      (valid_string target) \<longrightarrow>
      ((string_length source :: int) = n) \<longrightarrow>
      ((string_length target :: int) = n) \<longrightarrow>
      ((  (CharArray.full t ((string_length target :: int) + 1) (c_string target :: (int list)))
  ** (CharArray.full s ((string_length source :: int) + 1) (c_string source :: (int list)))) |-- (  \<lceil>(Spec source target (0::int))\<rceil>\<^sub>p))))"

abbreviation solver_return_wit_3_split_goal_spatial :: "bool" where
  "solver_return_wit_3_split_goal_spatial \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (retval::int).
      ((retval ~= 0) \<longrightarrow>
      (strncmp_result source target n retval) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id827::int. (((0 <= k_id827) & (k_id827 < (Zlength target))) \<longrightarrow> (((Znth k_id827 target 0) = 48) | ((Znth k_id827 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id828::int. (((0 <= k_id828) & (k_id828 < n)) \<longrightarrow> ((Znth k_id828 source 0) = 48))) \<longrightarrow>
      (valid_string source) \<longrightarrow>
      (valid_string target) \<longrightarrow>
      ((string_length source :: int) = n) \<longrightarrow>
      ((string_length target :: int) = n) \<longrightarrow>
      ((  (CharArray.full t ((string_length target :: int) + 1) (c_string target :: (int list)))
  ** (CharArray.full s ((string_length source :: int) + 1) (c_string source :: (int list)))) |-- (  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_return_wit_4 :: "bool" where
  "solver_return_wit_4 \<equiv>
    (
(\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (retval::int).
      ((retval = 0) \<longrightarrow>
      (strncmp_result source target n retval) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id830::int. (((0 <= k_id830) & (k_id830 < (Zlength target))) \<longrightarrow> (((Znth k_id830 target 0) = 48) | ((Znth k_id830 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id831::int. (((0 <= k_id831) & (k_id831 < n)) \<longrightarrow> ((Znth k_id831 source 0) = 48))) \<longrightarrow>
      (valid_string source) \<longrightarrow>
      (valid_string target) \<longrightarrow>
      ((string_length source :: int) = n) \<longrightarrow>
      ((string_length target :: int) = n) \<longrightarrow>
      ((  (store_string s source)
  ** (store_string t target)
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(Spec source target (1::int))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))))))) \<or>
(
(\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (retval::int).
      ((retval = 0) \<longrightarrow>
      (strncmp_result source target n retval) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k_id832::int. (((0 <= k_id832) & (k_id832 < (Zlength source))) \<longrightarrow> (((Znth k_id832 source 0) = 48) | ((Znth k_id832 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id833::int. (((0 <= k_id833) & (k_id833 < (Zlength target))) \<longrightarrow> (((Znth k_id833 target 0) = 48) | ((Znth k_id833 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id834::int. (((0 <= k_id834) & (k_id834 < n)) \<longrightarrow> ((Znth k_id834 source 0) = 48))) \<longrightarrow>
      (valid_string source) \<longrightarrow>
      (valid_string target) \<longrightarrow>
      ((string_length source :: int) = n) \<longrightarrow>
      ((string_length target :: int) = n) \<longrightarrow>
      ((  (CharArray.full t ((string_length target :: int) + 1) (c_string target :: (int list)))
  ** (CharArray.full s ((string_length source :: int) + 1) (c_string source :: (int list)))) |-- (  \<lceil>(Spec source target (1::int))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list)))))))))"

abbreviation solver_return_wit_4_split_goal_1 :: "bool" where
  "solver_return_wit_4_split_goal_1 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (retval::int).
      ((retval = 0) \<longrightarrow>
      (strncmp_result source target n retval) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id836::int. (((0 <= k_id836) & (k_id836 < (Zlength target))) \<longrightarrow> (((Znth k_id836 target 0) = 48) | ((Znth k_id836 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id837::int. (((0 <= k_id837) & (k_id837 < n)) \<longrightarrow> ((Znth k_id837 source 0) = 48))) \<longrightarrow>
      (valid_string source) \<longrightarrow>
      (valid_string target) \<longrightarrow>
      ((string_length source :: int) = n) \<longrightarrow>
      ((string_length target :: int) = n) \<longrightarrow>
      ((  (CharArray.full t ((string_length target :: int) + 1) (c_string target :: (int list)))
  ** (CharArray.full s ((string_length source :: int) + 1) (c_string source :: (int list)))) |-- (  \<lceil>(Spec source target (1::int))\<rceil>\<^sub>p))))"

abbreviation solver_return_wit_4_split_goal_spatial :: "bool" where
  "solver_return_wit_4_split_goal_spatial \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (retval::int).
      ((retval = 0) \<longrightarrow>
      (strncmp_result source target n retval) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id839::int. (((0 <= k_id839) & (k_id839 < (Zlength target))) \<longrightarrow> (((Znth k_id839 target 0) = 48) | ((Znth k_id839 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id840::int. (((0 <= k_id840) & (k_id840 < n)) \<longrightarrow> ((Znth k_id840 source 0) = 48))) \<longrightarrow>
      (valid_string source) \<longrightarrow>
      (valid_string target) \<longrightarrow>
      ((string_length source :: int) = n) \<longrightarrow>
      ((string_length target :: int) = n) \<longrightarrow>
      ((  (CharArray.full t ((string_length target :: int) + 1) (c_string target :: (int list)))
  ** (CharArray.full s ((string_length source :: int) + 1) (c_string source :: (int list)))) |-- (  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id842::int. (((0 <= k_id842) & (k_id842 < (Zlength target))) \<longrightarrow> (((Znth k_id842 target 0) = 48) | ((Znth k_id842 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id843::int. (((0 <= k_id843) & (k_id843 < i)) \<longrightarrow> ((Znth k_id843 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength target))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>((Zlength source) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength target) = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id844::int. (((0 <= k_id844) & (k_id844 < (Zlength source))) \<longrightarrow> (((Znth k_id844 source 0) = 48) | ((Znth k_id844 source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id845::int. (((0 <= k_id845) & (k_id845 < (Zlength target))) \<longrightarrow> (((Znth k_id845 target 0) = 48) | ((Znth k_id845 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id846::int. (((0 <= k_id846) & (k_id846 < i)) \<longrightarrow> ((Znth k_id846 source 0) = 48)))\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (source @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int).
      ((n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id848::int. (((0 <= k_id848) & (k_id848 < (Zlength target))) \<longrightarrow> (((Znth k_id848 target 0) = 48) | ((Znth k_id848 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id849::int. (((0 <= k_id849) & (k_id849 < n)) \<longrightarrow> ((Znth k_id849 source 0) = 48))) \<longrightarrow>
      (valid_string source) \<longrightarrow>
      (valid_string target) \<longrightarrow>
      ((string_length source :: int) = n) \<longrightarrow>
      ((string_length target :: int) = n) \<longrightarrow>
      ((  (store_string s source)
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (store_string t target)
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(valid_string source)\<rceil>\<^sub>p &&
  \<lceil>(valid_string target)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length source :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length target :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength target))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>((Zlength source) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength target) = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id850::int. (((0 <= k_id850) & (k_id850 < (Zlength source))) \<longrightarrow> (((Znth k_id850 source 0) = 48) | ((Znth k_id850 source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id851::int. (((0 <= k_id851) & (k_id851 < (Zlength target))) \<longrightarrow> (((Znth k_id851 target 0) = 48) | ((Znth k_id851 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(i = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id852::int. (((0 <= k_id852) & (k_id852 < n)) \<longrightarrow> ((Znth k_id852 source 0) = 48)))\<rceil>\<^sub>p &&
  \<lceil>(valid_string source)\<rceil>\<^sub>p &&
  \<lceil>(valid_string target)\<rceil>\<^sub>p &&
  \<lceil>((string_length source :: int) = n)\<rceil>\<^sub>p &&
  \<lceil>((string_length target :: int) = n)\<rceil>\<^sub>p
  &&  (store_string s source)
  ** (store_string t target)
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.undef_seg t (n + 1) (200005::int))))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (source::(int list)) (target::(int list)) (s::int) (t::int) (n::int) (i::int) (j::int).
      ((j < i) \<longrightarrow>
      (n = (Zlength source)) \<longrightarrow>
      (n = (Zlength target)) \<longrightarrow>
      (1 <= (Zlength source)) \<longrightarrow>
      ((Zlength source) <= 200000) \<longrightarrow>
      ((Zlength target) = (Zlength source)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id854::int. (((0 <= k_id854) & (k_id854 < (Zlength target))) \<longrightarrow> (((Znth k_id854 target 0) = 48) | ((Znth k_id854 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id855::int. (((0 <= k_id855) & (k_id855 < i)) \<longrightarrow> ((Znth k_id855 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id856::int. (((0 <= k_id856) & (k_id856 < j)) \<longrightarrow> ((Znth k_id856 target 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(j < i)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength target))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>((Zlength source) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength target) = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id857::int. (((0 <= k_id857) & (k_id857 < (Zlength source))) \<longrightarrow> (((Znth k_id857 source 0) = 48) | ((Znth k_id857 source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id858::int. (((0 <= k_id858) & (k_id858 < (Zlength target))) \<longrightarrow> (((Znth k_id858 target 0) = 48) | ((Znth k_id858 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth i source 0) = 49)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id859::int. (((0 <= k_id859) & (k_id859 < i)) \<longrightarrow> ((Znth k_id859 source 0) = 48)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= i)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id860::int. (((0 <= k_id860) & (k_id860 < j)) \<longrightarrow> ((Znth k_id860 target 0) = 48)))\<rceil>\<^sub>p
  &&  (store_char (t + (j * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth j (target @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i t j (0::int) (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.undef_seg t (n + 1) (200005::int))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MAX", "CharArray.missing_i", "Spec", "Stdlib_StringLib.valid_string", "strncmp_result", "CharArray.undef_seg", "Zlength", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P020_1994B_fun_game_goal_Operations  + qcp_strategy_1: string_strategy_goal.string_Strategy_Correct 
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
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_entail_wit_3: "solver_entail_wit_3"
  and proof_of_solver_entail_wit_4: "solver_entail_wit_4"
  and proof_of_solver_entail_wit_5: "solver_entail_wit_5"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_return_wit_3: "solver_return_wit_3"
  and proof_of_solver_return_wit_4: "solver_return_wit_4"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"

end
