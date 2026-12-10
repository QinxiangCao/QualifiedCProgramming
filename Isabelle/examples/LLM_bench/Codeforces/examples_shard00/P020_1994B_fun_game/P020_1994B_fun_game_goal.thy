theory P020_1994B_fun_game_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_string.Stdlib_StringLib" "P020_1994B_fun_game_lib" "Strategy_string.string_strategy_goal"
begin

named_theorems P020_1994B_fun_game_goal_vc_proofs "Primary VC proofs"

locale P020_1994B_fun_game_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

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
      (\<forall> i_id605::int. (((0 <= i_id605) & (i_id605 < (Zlength target))) \<longrightarrow> (((Znth i_id605 target 0) = 48) | ((Znth i_id605 target 0) = 49)))) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''s'') # PTR |-> s)
  ** (&(''t'') # PTR |-> t)
  ** (&(''n'') # INT |-> n)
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
      (\<forall> k_id607::int. (((0 <= k_id607) & (k_id607 < (Zlength target))) \<longrightarrow> (((Znth k_id607 target 0) = 48) | ((Znth k_id607 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id608::int. (((0 <= k_id608) & (k_id608 < i)) \<longrightarrow> ((Znth k_id608 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''t'') # PTR |-> t)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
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
      (\<forall> k_id610::int. (((0 <= k_id610) & (k_id610 < (Zlength target))) \<longrightarrow> (((Znth k_id610 target 0) = 48) | ((Znth k_id610 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id611::int. (((0 <= k_id611) & (k_id611 < i)) \<longrightarrow> ((Znth k_id611 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''t'') # PTR |-> t)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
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
      (\<forall> k_id613::int. (((0 <= k_id613) & (k_id613 < (Zlength target))) \<longrightarrow> (((Znth k_id613 target 0) = 48) | ((Znth k_id613 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id614::int. (((0 <= k_id614) & (k_id614 < i)) \<longrightarrow> ((Znth k_id614 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''t'') # PTR |-> t)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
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
      (\<forall> k_id616::int. (((0 <= k_id616) & (k_id616 < (Zlength target))) \<longrightarrow> (((Znth k_id616 target 0) = 48) | ((Znth k_id616 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id617::int. (((0 <= k_id617) & (k_id617 < i)) \<longrightarrow> ((Znth k_id617 source 0) = 48))) \<longrightarrow>
      ((  (&(''s'') # PTR |-> s)
  ** (&(''t'') # PTR |-> t)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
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
      (\<forall> k_id619::int. (((0 <= k_id619) & (k_id619 < (Zlength target))) \<longrightarrow> (((Znth k_id619 target 0) = 48) | ((Znth k_id619 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id620::int. (((0 <= k_id620) & (k_id620 < i)) \<longrightarrow> ((Znth k_id620 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''t'') # PTR |-> t)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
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
      (\<forall> k_id622::int. (((0 <= k_id622) & (k_id622 < (Zlength target))) \<longrightarrow> (((Znth k_id622 target 0) = 48) | ((Znth k_id622 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id623::int. (((0 <= k_id623) & (k_id623 < n)) \<longrightarrow> ((Znth k_id623 source 0) = 48))) \<longrightarrow>
      (valid_string source) \<longrightarrow>
      (valid_string target) \<longrightarrow>
      ((string_length source :: int) = n) \<longrightarrow>
      ((string_length target :: int) = n) \<longrightarrow>
      ((  (store_string s source)
  ** (store_string t target)
  ** (&(''s'') # PTR |-> s)
  ** (&(''t'') # PTR |-> t)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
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
      (\<forall> k_id625::int. (((0 <= k_id625) & (k_id625 < (Zlength target))) \<longrightarrow> (((Znth k_id625 target 0) = 48) | ((Znth k_id625 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id626::int. (((0 <= k_id626) & (k_id626 < i)) \<longrightarrow> ((Znth k_id626 source 0) = 48))) \<longrightarrow>
      ((  (&(''j'') # INT |->_)
  ** (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''t'') # PTR |-> t)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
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
      (\<forall> k_id628::int. (((0 <= k_id628) & (k_id628 < (Zlength target))) \<longrightarrow> (((Znth k_id628 target 0) = 48) | ((Znth k_id628 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id629::int. (((0 <= k_id629) & (k_id629 < i)) \<longrightarrow> ((Znth k_id629 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id630::int. (((0 <= k_id630) & (k_id630 < j)) \<longrightarrow> ((Znth k_id630 target 0) = 48))) \<longrightarrow>
      ((  (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''t'') # PTR |-> t)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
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
      (\<forall> k_id632::int. (((0 <= k_id632) & (k_id632 < (Zlength target))) \<longrightarrow> (((Znth k_id632 target 0) = 48) | ((Znth k_id632 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id633::int. (((0 <= k_id633) & (k_id633 < i)) \<longrightarrow> ((Znth k_id633 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id634::int. (((0 <= k_id634) & (k_id634 < j)) \<longrightarrow> ((Znth k_id634 target 0) = 48))) \<longrightarrow>
      ((  (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''t'') # PTR |-> t)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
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
      (\<forall> k_id636::int. (((0 <= k_id636) & (k_id636 < (Zlength target))) \<longrightarrow> (((Znth k_id636 target 0) = 48) | ((Znth k_id636 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id637::int. (((0 <= k_id637) & (k_id637 < i)) \<longrightarrow> ((Znth k_id637 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id638::int. (((0 <= k_id638) & (k_id638 < j)) \<longrightarrow> ((Znth k_id638 target 0) = 48))) \<longrightarrow>
      ((  (&(''s'') # PTR |-> s)
  ** (&(''t'') # PTR |-> t)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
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
      (\<forall> k_id640::int. (((0 <= k_id640) & (k_id640 < (Zlength target))) \<longrightarrow> (((Znth k_id640 target 0) = 48) | ((Znth k_id640 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id641::int. (((0 <= k_id641) & (k_id641 < i)) \<longrightarrow> ((Znth k_id641 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id642::int. (((0 <= k_id642) & (k_id642 < j)) \<longrightarrow> ((Znth k_id642 target 0) = 48))) \<longrightarrow>
      ((  (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''t'') # PTR |-> t)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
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
      (\<forall> k_id644::int. (((0 <= k_id644) & (k_id644 < (Zlength target))) \<longrightarrow> (((Znth k_id644 target 0) = 48) | ((Znth k_id644 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id645::int. (((0 <= k_id645) & (k_id645 < i)) \<longrightarrow> ((Znth k_id645 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id646::int. (((0 <= k_id646) & (k_id646 < j)) \<longrightarrow> ((Znth k_id646 target 0) = 48))) \<longrightarrow>
      ((  (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''t'') # PTR |-> t)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (&(''j'') # INT |-> j)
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
      (\<forall> i_id648::int. (((0 <= i_id648) & (i_id648 < (Zlength target))) \<longrightarrow> (((Znth i_id648 target 0) = 48) | ((Znth i_id648 target 0) = 49)))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(n = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength target))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>((Zlength source) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength target) = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < (Zlength source))) \<longrightarrow> (((Znth k source 0) = 48) | ((Znth k source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id650::int. (((0 <= k_id650) & (k_id650 < (Zlength target))) \<longrightarrow> (((Znth k_id650 target 0) = 48) | ((Znth k_id650 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id651::int. (((0 <= k_id651) & (k_id651 < 0)) \<longrightarrow> ((Znth k_id651 source 0) = 48)))\<rceil>\<^sub>p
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
      (\<forall> i_id652::int. (((0 <= i_id652) & (i_id652 < (Zlength source))) \<longrightarrow> (((Znth i_id652 source 0) = 48) | ((Znth i_id652 source 0) = 49)))) \<longrightarrow>
      (\<forall> i_id653::int. (((0 <= i_id653) & (i_id653 < (Zlength target))) \<longrightarrow> (((Znth i_id653 target 0) = 48) | ((Znth i_id653 target 0) = 49)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id654::int. (((0 <= k_id654) & (k_id654 < 0)) \<longrightarrow> ((Znth k_id654 source 0) = 48)))\<rceil>\<^sub>p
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
      (\<forall> i_id656::int. (((0 <= i_id656) & (i_id656 < (Zlength target))) \<longrightarrow> (((Znth i_id656 target 0) = 48) | ((Znth i_id656 target 0) = 49)))) \<longrightarrow>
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
      (\<forall> k_id659::int. (((0 <= k_id659) & (k_id659 < (Zlength target))) \<longrightarrow> (((Znth k_id659 target 0) = 48) | ((Znth k_id659 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id660::int. (((0 <= k_id660) & (k_id660 < i)) \<longrightarrow> ((Znth k_id660 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(n = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength target))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>((Zlength source) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength target) = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id661::int. (((0 <= k_id661) & (k_id661 < (Zlength source))) \<longrightarrow> (((Znth k_id661 source 0) = 48) | ((Znth k_id661 source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id662::int. (((0 <= k_id662) & (k_id662 < (Zlength target))) \<longrightarrow> (((Znth k_id662 target 0) = 48) | ((Znth k_id662 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id663::int. (((0 <= k_id663) & (k_id663 < (i + 1))) \<longrightarrow> ((Znth k_id663 source 0) = 48)))\<rceil>\<^sub>p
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
      (\<forall> k_id664::int. (((0 <= k_id664) & (k_id664 < (Zlength source))) \<longrightarrow> (((Znth k_id664 source 0) = 48) | ((Znth k_id664 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id665::int. (((0 <= k_id665) & (k_id665 < (Zlength target))) \<longrightarrow> (((Znth k_id665 target 0) = 48) | ((Znth k_id665 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id666::int. (((0 <= k_id666) & (k_id666 < i)) \<longrightarrow> ((Znth k_id666 source 0) = 48))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id667::int. (((0 <= k_id667) & (k_id667 < (i + 1))) \<longrightarrow> ((Znth k_id667 source 0) = 48)))\<rceil>\<^sub>p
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
      (\<forall> k_id669::int. (((0 <= k_id669) & (k_id669 < (Zlength target))) \<longrightarrow> (((Znth k_id669 target 0) = 48) | ((Znth k_id669 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id670::int. (((0 <= k_id670) & (k_id670 < i)) \<longrightarrow> ((Znth k_id670 source 0) = 48))) \<longrightarrow>
      (\<forall> k_id671::int. (((0 <= k_id671) & (k_id671 < (i + 1))) \<longrightarrow> ((Znth k_id671 source 0) = 48)))))"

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
      (\<forall> k_id673::int. (((0 <= k_id673) & (k_id673 < (Zlength target))) \<longrightarrow> (((Znth k_id673 target 0) = 48) | ((Znth k_id673 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id674::int. (((0 <= k_id674) & (k_id674 < i)) \<longrightarrow> ((Znth k_id674 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(n = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength target))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>((Zlength source) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength target) = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id675::int. (((0 <= k_id675) & (k_id675 < (Zlength source))) \<longrightarrow> (((Znth k_id675 source 0) = 48) | ((Znth k_id675 source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id676::int. (((0 <= k_id676) & (k_id676 < (Zlength target))) \<longrightarrow> (((Znth k_id676 target 0) = 48) | ((Znth k_id676 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(i = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id677::int. (((0 <= k_id677) & (k_id677 < n)) \<longrightarrow> ((Znth k_id677 source 0) = 48)))\<rceil>\<^sub>p &&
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
      (\<forall> k_id678::int. (((0 <= k_id678) & (k_id678 < (Zlength source))) \<longrightarrow> (((Znth k_id678 source 0) = 48) | ((Znth k_id678 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id679::int. (((0 <= k_id679) & (k_id679 < (Zlength target))) \<longrightarrow> (((Znth k_id679 target 0) = 48) | ((Znth k_id679 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id680::int. (((0 <= k_id680) & (k_id680 < i)) \<longrightarrow> ((Znth k_id680 source 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id682::int. (((0 <= k_id682) & (k_id682 < (Zlength target))) \<longrightarrow> (((Znth k_id682 target 0) = 48) | ((Znth k_id682 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id683::int. (((0 <= k_id683) & (k_id683 < i)) \<longrightarrow> ((Znth k_id683 source 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id685::int. (((0 <= k_id685) & (k_id685 < (Zlength target))) \<longrightarrow> (((Znth k_id685 target 0) = 48) | ((Znth k_id685 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id686::int. (((0 <= k_id686) & (k_id686 < i)) \<longrightarrow> ((Znth k_id686 source 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id688::int. (((0 <= k_id688) & (k_id688 < (Zlength target))) \<longrightarrow> (((Znth k_id688 target 0) = 48) | ((Znth k_id688 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id689::int. (((0 <= k_id689) & (k_id689 < i)) \<longrightarrow> ((Znth k_id689 source 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id691::int. (((0 <= k_id691) & (k_id691 < (Zlength target))) \<longrightarrow> (((Znth k_id691 target 0) = 48) | ((Znth k_id691 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id692::int. (((0 <= k_id692) & (k_id692 < i)) \<longrightarrow> ((Znth k_id692 source 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id694::int. (((0 <= k_id694) & (k_id694 < (Zlength target))) \<longrightarrow> (((Znth k_id694 target 0) = 48) | ((Znth k_id694 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id695::int. (((0 <= k_id695) & (k_id695 < i)) \<longrightarrow> ((Znth k_id695 source 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id697::int. (((0 <= k_id697) & (k_id697 < (Zlength target))) \<longrightarrow> (((Znth k_id697 target 0) = 48) | ((Znth k_id697 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id698::int. (((0 <= k_id698) & (k_id698 < i)) \<longrightarrow> ((Znth k_id698 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(n = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength target))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>((Zlength source) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength target) = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id699::int. (((0 <= k_id699) & (k_id699 < (Zlength source))) \<longrightarrow> (((Znth k_id699 source 0) = 48) | ((Znth k_id699 source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id700::int. (((0 <= k_id700) & (k_id700 < (Zlength target))) \<longrightarrow> (((Znth k_id700 target 0) = 48) | ((Znth k_id700 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth i source 0) = 49)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id701::int. (((0 <= k_id701) & (k_id701 < i)) \<longrightarrow> ((Znth k_id701 source 0) = 48)))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id702::int. (((0 <= k_id702) & (k_id702 < 0)) \<longrightarrow> ((Znth k_id702 target 0) = 48)))\<rceil>\<^sub>p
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
      (\<forall> k_id703::int. (((0 <= k_id703) & (k_id703 < (Zlength source))) \<longrightarrow> (((Znth k_id703 source 0) = 48) | ((Znth k_id703 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id704::int. (((0 <= k_id704) & (k_id704 < (Zlength target))) \<longrightarrow> (((Znth k_id704 target 0) = 48) | ((Znth k_id704 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id705::int. (((0 <= k_id705) & (k_id705 < i)) \<longrightarrow> ((Znth k_id705 source 0) = 48))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id706::int. (((0 <= k_id706) & (k_id706 < 0)) \<longrightarrow> ((Znth k_id706 target 0) = 48)))\<rceil>\<^sub>p &&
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
      (\<forall> k_id708::int. (((0 <= k_id708) & (k_id708 < (Zlength target))) \<longrightarrow> (((Znth k_id708 target 0) = 48) | ((Znth k_id708 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id709::int. (((0 <= k_id709) & (k_id709 < i)) \<longrightarrow> ((Znth k_id709 source 0) = 48))) \<longrightarrow>
      (\<forall> k_id710::int. (((0 <= k_id710) & (k_id710 < 0)) \<longrightarrow> ((Znth k_id710 target 0) = 48)))))"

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
      (\<forall> k_id712::int. (((0 <= k_id712) & (k_id712 < (Zlength target))) \<longrightarrow> (((Znth k_id712 target 0) = 48) | ((Znth k_id712 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id713::int. (((0 <= k_id713) & (k_id713 < i)) \<longrightarrow> ((Znth k_id713 source 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id715::int. (((0 <= k_id715) & (k_id715 < (Zlength target))) \<longrightarrow> (((Znth k_id715 target 0) = 48) | ((Znth k_id715 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id716::int. (((0 <= k_id716) & (k_id716 < i)) \<longrightarrow> ((Znth k_id716 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id717::int. (((0 <= k_id717) & (k_id717 < j)) \<longrightarrow> ((Znth k_id717 target 0) = 48))) \<longrightarrow>
      ((  (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(n = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength target))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>((Zlength source) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength target) = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id718::int. (((0 <= k_id718) & (k_id718 < (Zlength source))) \<longrightarrow> (((Znth k_id718 source 0) = 48) | ((Znth k_id718 source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id719::int. (((0 <= k_id719) & (k_id719 < (Zlength target))) \<longrightarrow> (((Znth k_id719 target 0) = 48) | ((Znth k_id719 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth i source 0) = 49)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id720::int. (((0 <= k_id720) & (k_id720 < i)) \<longrightarrow> ((Znth k_id720 source 0) = 48)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id721::int. (((0 <= k_id721) & (k_id721 < (j + 1))) \<longrightarrow> ((Znth k_id721 target 0) = 48)))\<rceil>\<^sub>p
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
      (\<forall> k_id722::int. (((0 <= k_id722) & (k_id722 < (Zlength source))) \<longrightarrow> (((Znth k_id722 source 0) = 48) | ((Znth k_id722 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id723::int. (((0 <= k_id723) & (k_id723 < (Zlength target))) \<longrightarrow> (((Znth k_id723 target 0) = 48) | ((Znth k_id723 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id724::int. (((0 <= k_id724) & (k_id724 < i)) \<longrightarrow> ((Znth k_id724 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id725::int. (((0 <= k_id725) & (k_id725 < j)) \<longrightarrow> ((Znth k_id725 target 0) = 48))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id726::int. (((0 <= k_id726) & (k_id726 < (j + 1))) \<longrightarrow> ((Znth k_id726 target 0) = 48)))\<rceil>\<^sub>p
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
      (\<forall> k_id728::int. (((0 <= k_id728) & (k_id728 < (Zlength target))) \<longrightarrow> (((Znth k_id728 target 0) = 48) | ((Znth k_id728 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id729::int. (((0 <= k_id729) & (k_id729 < i)) \<longrightarrow> ((Znth k_id729 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id730::int. (((0 <= k_id730) & (k_id730 < j)) \<longrightarrow> ((Znth k_id730 target 0) = 48))) \<longrightarrow>
      (\<forall> k_id731::int. (((0 <= k_id731) & (k_id731 < (j + 1))) \<longrightarrow> ((Znth k_id731 target 0) = 48)))))"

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
      (\<forall> k_id733::int. (((0 <= k_id733) & (k_id733 < (Zlength target))) \<longrightarrow> (((Znth k_id733 target 0) = 48) | ((Znth k_id733 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id734::int. (((0 <= k_id734) & (k_id734 < i)) \<longrightarrow> ((Znth k_id734 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id735::int. (((0 <= k_id735) & (k_id735 < j)) \<longrightarrow> ((Znth k_id735 target 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id736::int. (((0 <= k_id736) & (k_id736 < (Zlength source))) \<longrightarrow> (((Znth k_id736 source 0) = 48) | ((Znth k_id736 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id737::int. (((0 <= k_id737) & (k_id737 < (Zlength target))) \<longrightarrow> (((Znth k_id737 target 0) = 48) | ((Znth k_id737 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id738::int. (((0 <= k_id738) & (k_id738 < i)) \<longrightarrow> ((Znth k_id738 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id739::int. (((0 <= k_id739) & (k_id739 < j)) \<longrightarrow> ((Znth k_id739 target 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id741::int. (((0 <= k_id741) & (k_id741 < (Zlength target))) \<longrightarrow> (((Znth k_id741 target 0) = 48) | ((Znth k_id741 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id742::int. (((0 <= k_id742) & (k_id742 < i)) \<longrightarrow> ((Znth k_id742 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id743::int. (((0 <= k_id743) & (k_id743 < j)) \<longrightarrow> ((Znth k_id743 target 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id745::int. (((0 <= k_id745) & (k_id745 < (Zlength target))) \<longrightarrow> (((Znth k_id745 target 0) = 48) | ((Znth k_id745 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id746::int. (((0 <= k_id746) & (k_id746 < i)) \<longrightarrow> ((Znth k_id746 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id747::int. (((0 <= k_id747) & (k_id747 < j)) \<longrightarrow> ((Znth k_id747 target 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id748::int. (((0 <= k_id748) & (k_id748 < (Zlength source))) \<longrightarrow> (((Znth k_id748 source 0) = 48) | ((Znth k_id748 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id749::int. (((0 <= k_id749) & (k_id749 < (Zlength target))) \<longrightarrow> (((Znth k_id749 target 0) = 48) | ((Znth k_id749 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id750::int. (((0 <= k_id750) & (k_id750 < i)) \<longrightarrow> ((Znth k_id750 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id751::int. (((0 <= k_id751) & (k_id751 < j)) \<longrightarrow> ((Znth k_id751 target 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id753::int. (((0 <= k_id753) & (k_id753 < (Zlength target))) \<longrightarrow> (((Znth k_id753 target 0) = 48) | ((Znth k_id753 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id754::int. (((0 <= k_id754) & (k_id754 < i)) \<longrightarrow> ((Znth k_id754 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id755::int. (((0 <= k_id755) & (k_id755 < j)) \<longrightarrow> ((Znth k_id755 target 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id757::int. (((0 <= k_id757) & (k_id757 < (Zlength target))) \<longrightarrow> (((Znth k_id757 target 0) = 48) | ((Znth k_id757 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id758::int. (((0 <= k_id758) & (k_id758 < n)) \<longrightarrow> ((Znth k_id758 source 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id759::int. (((0 <= k_id759) & (k_id759 < (Zlength source))) \<longrightarrow> (((Znth k_id759 source 0) = 48) | ((Znth k_id759 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id760::int. (((0 <= k_id760) & (k_id760 < (Zlength target))) \<longrightarrow> (((Znth k_id760 target 0) = 48) | ((Znth k_id760 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id761::int. (((0 <= k_id761) & (k_id761 < n)) \<longrightarrow> ((Znth k_id761 source 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id763::int. (((0 <= k_id763) & (k_id763 < (Zlength target))) \<longrightarrow> (((Znth k_id763 target 0) = 48) | ((Znth k_id763 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id764::int. (((0 <= k_id764) & (k_id764 < n)) \<longrightarrow> ((Znth k_id764 source 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id766::int. (((0 <= k_id766) & (k_id766 < (Zlength target))) \<longrightarrow> (((Znth k_id766 target 0) = 48) | ((Znth k_id766 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id767::int. (((0 <= k_id767) & (k_id767 < n)) \<longrightarrow> ((Znth k_id767 source 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id769::int. (((0 <= k_id769) & (k_id769 < (Zlength target))) \<longrightarrow> (((Znth k_id769 target 0) = 48) | ((Znth k_id769 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id770::int. (((0 <= k_id770) & (k_id770 < n)) \<longrightarrow> ((Znth k_id770 source 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id771::int. (((0 <= k_id771) & (k_id771 < (Zlength source))) \<longrightarrow> (((Znth k_id771 source 0) = 48) | ((Znth k_id771 source 0) = 49)))) \<longrightarrow>
      (\<forall> k_id772::int. (((0 <= k_id772) & (k_id772 < (Zlength target))) \<longrightarrow> (((Znth k_id772 target 0) = 48) | ((Znth k_id772 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id773::int. (((0 <= k_id773) & (k_id773 < n)) \<longrightarrow> ((Znth k_id773 source 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id775::int. (((0 <= k_id775) & (k_id775 < (Zlength target))) \<longrightarrow> (((Znth k_id775 target 0) = 48) | ((Znth k_id775 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id776::int. (((0 <= k_id776) & (k_id776 < n)) \<longrightarrow> ((Znth k_id776 source 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id778::int. (((0 <= k_id778) & (k_id778 < (Zlength target))) \<longrightarrow> (((Znth k_id778 target 0) = 48) | ((Znth k_id778 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id779::int. (((0 <= k_id779) & (k_id779 < n)) \<longrightarrow> ((Znth k_id779 source 0) = 48))) \<longrightarrow>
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
      (\<forall> k_id781::int. (((0 <= k_id781) & (k_id781 < (Zlength target))) \<longrightarrow> (((Znth k_id781 target 0) = 48) | ((Znth k_id781 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id782::int. (((0 <= k_id782) & (k_id782 < i)) \<longrightarrow> ((Znth k_id782 source 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength target))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>((Zlength source) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength target) = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id783::int. (((0 <= k_id783) & (k_id783 < (Zlength source))) \<longrightarrow> (((Znth k_id783 source 0) = 48) | ((Znth k_id783 source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id784::int. (((0 <= k_id784) & (k_id784 < (Zlength target))) \<longrightarrow> (((Znth k_id784 target 0) = 48) | ((Znth k_id784 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id785::int. (((0 <= k_id785) & (k_id785 < i)) \<longrightarrow> ((Znth k_id785 source 0) = 48)))\<rceil>\<^sub>p
  &&  (store_char (s + (i * sizeof(CHAR))) (Znth i (source @ ((0::int) # ([] :: int list))) 0))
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
      (\<forall> k_id787::int. (((0 <= k_id787) & (k_id787 < (Zlength target))) \<longrightarrow> (((Znth k_id787 target 0) = 48) | ((Znth k_id787 target 0) = 49)))) \<longrightarrow>
      (i = n) \<longrightarrow>
      (\<forall> k_id788::int. (((0 <= k_id788) & (k_id788 < n)) \<longrightarrow> ((Znth k_id788 source 0) = 48))) \<longrightarrow>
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
  \<lceil>(\<forall> k_id789::int. (((0 <= k_id789) & (k_id789 < (Zlength source))) \<longrightarrow> (((Znth k_id789 source 0) = 48) | ((Znth k_id789 source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id790::int. (((0 <= k_id790) & (k_id790 < (Zlength target))) \<longrightarrow> (((Znth k_id790 target 0) = 48) | ((Znth k_id790 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(i = n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id791::int. (((0 <= k_id791) & (k_id791 < n)) \<longrightarrow> ((Znth k_id791 source 0) = 48)))\<rceil>\<^sub>p &&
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
      (\<forall> k_id793::int. (((0 <= k_id793) & (k_id793 < (Zlength target))) \<longrightarrow> (((Znth k_id793 target 0) = 48) | ((Znth k_id793 target 0) = 49)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      ((Znth i source 0) = 49) \<longrightarrow>
      (\<forall> k_id794::int. (((0 <= k_id794) & (k_id794 < i)) \<longrightarrow> ((Znth k_id794 source 0) = 48))) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= i) \<longrightarrow>
      (\<forall> k_id795::int. (((0 <= k_id795) & (k_id795 < j)) \<longrightarrow> ((Znth k_id795 target 0) = 48))) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.full t (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg t (n + 1) (200005::int))) |-- (  \<lceil>(j < i)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength target))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>((Zlength source) <= 200000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength target) = (Zlength source))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id796::int. (((0 <= k_id796) & (k_id796 < (Zlength source))) \<longrightarrow> (((Znth k_id796 source 0) = 48) | ((Znth k_id796 source 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id797::int. (((0 <= k_id797) & (k_id797 < (Zlength target))) \<longrightarrow> (((Znth k_id797 target 0) = 48) | ((Znth k_id797 target 0) = 49))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth i source 0) = 49)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id798::int. (((0 <= k_id798) & (k_id798 < i)) \<longrightarrow> ((Znth k_id798 source 0) = 48)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= i)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id799::int. (((0 <= k_id799) & (k_id799 < j)) \<longrightarrow> ((Znth k_id799 target 0) = 48)))\<rceil>\<^sub>p
  &&  (store_char (t + (j * sizeof(CHAR))) (Znth j (target @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i t j (0::int) (n + 1) (target @ ((0::int) # ([] :: int list))))
  ** (CharArray.full s (n + 1) (source @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg s (n + 1) (200005::int))
  ** (CharArray.undef_seg t (n + 1) (200005::int))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MAX", "CharArray.missing_i", "Spec", "Stdlib_StringLib.valid_string", "strncmp_result", "CharArray.undef_seg", "Zlength", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P020_1994B_fun_game_goal_Operations  + string_strategy_goal.string_Strategy_Correct 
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
