theory P015_2051C_preparing_for_the_exam_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P015_2051C_preparing_for_the_exam_lib"
begin

named_theorems P015_2051C_preparing_for_the_exam_goal_vc_proofs "Primary VC proofs"

locale P015_2051C_preparing_for_the_exam_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int).
      ((Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> q::int. ((known_questions q) \<longrightarrow> ((1 <= q) & (q <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''only'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int).
      ((Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> q::int. ((known_questions q) \<longrightarrow> ((1 <= q) & (q <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''unknown'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int).
      ((Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> q::int. ((known_questions q) \<longrightarrow> ((1 <= q) & (q <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''q'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (q::int) (unknown::int) (only::int).
      (((Znth q known_flags 0) = 0) \<longrightarrow>
      (q <= n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full known (n + 1) known_flags)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''q'') # INT |-> q)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))) |-- (  \<lceil>((unknown + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (unknown + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (q::int) (unknown::int) (only::int).
      (((Znth q known_flags 0) = 0) \<longrightarrow>
      (q <= n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full known (n + 1) known_flags)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''q'') # INT |-> q)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (q::int) (unknown::int) (only::int).
      (((Znth q known_flags 0) = 0) \<longrightarrow>
      (q <= n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full known (n + 1) known_flags)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''q'') # INT |-> q)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> (unknown + 1))
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> q)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))) |-- (  \<lceil>((q + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (q + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (q::int) (unknown::int) (only::int).
      (((Znth q known_flags 0) = 0) \<longrightarrow>
      (q <= n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full known (n + 1) known_flags)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''q'') # INT |-> q)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> (unknown + 1))
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> q)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (q::int) (unknown::int) (only::int).
      (((Znth q known_flags 0) ~= 0) \<longrightarrow>
      (q <= n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full known (n + 1) known_flags)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''q'') # INT |-> q)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))) |-- (  \<lceil>((q + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (q + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (q::int) (unknown::int) (only::int).
      (((Znth q known_flags 0) ~= 0) \<longrightarrow>
      (q <= n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full known (n + 1) known_flags)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''q'') # INT |-> q)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (q::int) (unknown::int) (only::int).
      ((q > n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      (((Znth i missing 0) = only) \<longrightarrow>
      (unknown = 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full res (i + 1) (result_bytes @ ((49::int) # ([] :: int list))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** (IntArray.full a m missing)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      (((Znth i missing 0) = only) \<longrightarrow>
      (unknown = 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full res (i + 1) (result_bytes @ ((49::int) # ([] :: int list))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** (IntArray.full a m missing)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((unknown = 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full res (i + 1) (result_bytes @ ((49::int) # ([] :: int list))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((unknown = 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full res (i + 1) (result_bytes @ ((49::int) # ([] :: int list))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_15 :: "bool" where
  "solver_safety_wit_15 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((unknown ~= 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full res (i + 1) (result_bytes @ ((48::int) # ([] :: int list))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16 :: "bool" where
  "solver_safety_wit_16 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((unknown ~= 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full res (i + 1) (result_bytes @ ((48::int) # ([] :: int list))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_17 :: "bool" where
  "solver_safety_wit_17 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      (((Znth i missing 0) ~= only) \<longrightarrow>
      (unknown = 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full res (i + 1) (result_bytes @ ((48::int) # ([] :: int list))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** (IntArray.full a m missing)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_18 :: "bool" where
  "solver_safety_wit_18 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      (((Znth i missing 0) ~= only) \<longrightarrow>
      (unknown = 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full res (i + 1) (result_bytes @ ((48::int) # ([] :: int list))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** (IntArray.full a m missing)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_19 :: "bool" where
  "solver_safety_wit_19 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res i result_bytes)
  ** (CharArray.undef_seg res i (m + 1))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_20 :: "bool" where
  "solver_safety_wit_20 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res i result_bytes)
  ** (CharArray.undef_seg res i (m + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_21 :: "bool" where
  "solver_safety_wit_21 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      (((Znth i missing 0) = only) \<longrightarrow>
      (unknown = 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (IntArray.full a m missing)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)
  ** (CharArray.full res i result_bytes)
  ** (CharArray.undef_seg res i (m + 1))) |-- (  \<lceil>(49 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 49)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_22 :: "bool" where
  "solver_safety_wit_22 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((unknown = 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res i result_bytes)
  ** (CharArray.undef_seg res i (m + 1))) |-- (  \<lceil>(49 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 49)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_23 :: "bool" where
  "solver_safety_wit_23 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((unknown ~= 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res i result_bytes)
  ** (CharArray.undef_seg res i (m + 1))) |-- (  \<lceil>(48 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 48)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_24 :: "bool" where
  "solver_safety_wit_24 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      (((Znth i missing 0) ~= only) \<longrightarrow>
      (unknown = 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (IntArray.full a m missing)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)
  ** (CharArray.full res i result_bytes)
  ** (CharArray.undef_seg res i (m + 1))) |-- (  \<lceil>(48 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 48)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_25 :: "bool" where
  "solver_safety_wit_25 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((i >= m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''known'') # PTR |-> known)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)
  ** ((cenv_variable_address qcp_selected_env ''res'') # PTR |-> res)
  ** ((cenv_variable_address qcp_selected_env ''unknown'') # INT |-> unknown)
  ** ((cenv_variable_address qcp_selected_env ''only'') # INT |-> only)
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res i result_bytes)
  ** (CharArray.undef_seg res i (m + 1))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int).
      ((Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> q::int. ((known_questions q) \<longrightarrow> ((1 <= q) & (q <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))) |-- (  \<lceil>(Pre n missing known_questions)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id557::int. (((0 <= i_id557) & (i_id557 < m)) \<longrightarrow> ((1 <= (Znth i_id557 missing 0)) & ((Znth i_id557 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= (1 - 1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions (1::int) (0::int) (0::int))\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))))))) \<or>
(
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (m::int).
      ((Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i_id559::int. (((0 <= i_id559) & (i_id559 < m)) \<longrightarrow> ((1 <= (Znth i_id559 missing 0)) & ((Znth i_id559 missing 0) <= n)))) \<longrightarrow>
      (\<forall> q_id560::int. ((known_questions q_id560) \<longrightarrow> ((1 <= q_id560) & (q_id560 <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(UnknownPrefixSummary n known_questions (1::int) (0::int) (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (m::int).
      ((Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> q::int. ((known_questions q) \<longrightarrow> ((1 <= q) & (q <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (1::int) (0::int) (0::int))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (q::int) (unknown::int) (only::int).
      (((Znth q known_flags 0) = 0) \<longrightarrow>
      (q <= n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))) |-- (  \<lceil>(Pre n missing known_questions)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id565::int. (((0 <= i_id565) & (i_id565 < m)) \<longrightarrow> ((1 <= (Znth i_id565 missing 0)) & ((Znth i_id565 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id566::int. ((known_questions x_id566) \<longrightarrow> ((1 <= x_id566) & (x_id566 <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (q + 1))\<rceil>\<^sub>p &&
  \<lceil>((q + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (unknown + 1))\<rceil>\<^sub>p &&
  \<lceil>((unknown + 1) <= ((q + 1) - 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= q)\<rceil>\<^sub>p &&
  \<lceil>(q <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions (q + 1) (unknown + 1) q)\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))))))) \<or>
(
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (m::int) (q::int) (unknown::int) (only::int).
      (((Znth q known_flags 0) = 0) \<longrightarrow>
      (q <= n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i_id567::int. (((0 <= i_id567) & (i_id567 < m)) \<longrightarrow> ((1 <= (Znth i_id567 missing 0)) & ((Znth i_id567 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id568::int. ((known_questions x_id568) \<longrightarrow> ((1 <= x_id568) & (x_id568 <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(UnknownPrefixSummary n known_questions (q + 1) (unknown + 1) q)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_1_split_goal_1 :: "bool" where
  "solver_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (m::int) (q::int) (unknown::int) (only::int).
      (((Znth q known_flags 0) = 0) \<longrightarrow>
      (q <= n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (q + 1) (unknown + 1) q)))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (q::int) (unknown::int) (only::int).
      (((Znth q known_flags 0) ~= 0) \<longrightarrow>
      (q <= n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))) |-- (  \<lceil>(Pre n missing known_questions)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id573::int. (((0 <= i_id573) & (i_id573 < m)) \<longrightarrow> ((1 <= (Znth i_id573 missing 0)) & ((Znth i_id573 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id574::int. ((known_questions x_id574) \<longrightarrow> ((1 <= x_id574) & (x_id574 <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (q + 1))\<rceil>\<^sub>p &&
  \<lceil>((q + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= unknown)\<rceil>\<^sub>p &&
  \<lceil>(unknown <= ((q + 1) - 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= only)\<rceil>\<^sub>p &&
  \<lceil>(only <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions (q + 1) unknown only)\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))))))) \<or>
(
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (m::int) (q::int) (unknown::int) (only::int).
      (((Znth q known_flags 0) ~= 0) \<longrightarrow>
      (q <= n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i_id575::int. (((0 <= i_id575) & (i_id575 < m)) \<longrightarrow> ((1 <= (Znth i_id575 missing 0)) & ((Znth i_id575 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id576::int. ((known_questions x_id576) \<longrightarrow> ((1 <= x_id576) & (x_id576 <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(UnknownPrefixSummary n known_questions (q + 1) unknown only)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (m::int) (q::int) (unknown::int) (only::int).
      (((Znth q known_flags 0) ~= 0) \<longrightarrow>
      (q <= n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (q + 1) unknown only)))"

abbreviation solver_entail_wit_3 :: "bool" where
  "solver_entail_wit_3 \<equiv>
    (
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (q::int) (unknown::int) (only::int).
      ((q > n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))) |-- (  EX out::(int list). EX result_bytes::(int list).
  \<lceil>(Pre n missing known_questions)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id582::int. ((known_questions x_id582) \<longrightarrow> ((1 <= x_id582) & (x_id582 <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= m)\<rceil>\<^sub>p &&
  \<lceil>(0 <= unknown)\<rceil>\<^sub>p &&
  \<lceil>(unknown <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= only)\<rceil>\<^sub>p &&
  \<lceil>(only <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions (n + 1) unknown only)\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions (0::int) out result_bytes)\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res (0::int) result_bytes)
  ** (CharArray.undef_seg res (0::int) (m + 1))))))) \<or>
(
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (m::int) (q::int) (unknown::int) (only::int).
      ((q > n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i_id583::int. (((0 <= i_id583) & (i_id583 < m)) \<longrightarrow> ((1 <= (Znth i_id583 missing 0)) & ((Znth i_id583 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id584::int. ((known_questions x_id584) \<longrightarrow> ((1 <= x_id584) & (x_id584 <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  TT && emp ) |-- (  EX out::(int list).
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(unknown <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions (n + 1) unknown only)\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions (0::int) out ([] :: int list))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_1 :: "bool" where
  "solver_entail_wit_4_1 \<equiv>
    (
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      (((Znth i missing 0) = only) \<longrightarrow>
      (unknown = 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full res (i + 1) (result_bytes @ ((49::int) # ([] :: int list))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** (IntArray.full a m missing)
  ** (CharArray.full known (n + 1) known_flags)) |-- (  EX out_2::(int list). EX result_bytes_2::(int list).
  \<lceil>(Pre n missing known_questions)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id587::int. (((0 <= j_id587) & (j_id587 < m)) \<longrightarrow> ((1 <= (Znth j_id587 missing 0)) & ((Znth j_id587 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id588::int. ((known_questions x_id588) \<longrightarrow> ((1 <= x_id588) & (x_id588 <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= m)\<rceil>\<^sub>p &&
  \<lceil>(0 <= unknown)\<rceil>\<^sub>p &&
  \<lceil>(unknown <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= only)\<rceil>\<^sub>p &&
  \<lceil>(only <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions (n + 1) unknown only)\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions (i + 1) out_2 result_bytes_2)\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res (i + 1) result_bytes_2)
  ** (CharArray.undef_seg res (i + 1) (m + 1))))))) \<or>
(
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (m::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      (((Znth i missing 0) = only) \<longrightarrow>
      (unknown = 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j_id589::int. (((0 <= j_id589) & (j_id589 < m)) \<longrightarrow> ((1 <= (Znth j_id589 missing 0)) & ((Znth j_id589 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id590::int. ((known_questions x_id590) \<longrightarrow> ((1 <= x_id590) & (x_id590 <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  TT && emp ) |-- (  EX out_2::(int list).
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions (i + 1) out_2 (result_bytes @ ((49::int) # ([] :: int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_2 :: "bool" where
  "solver_entail_wit_4_2 \<equiv>
    (
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((unknown = 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full res (i + 1) (result_bytes @ ((49::int) # ([] :: int list))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)) |-- (  EX out_2::(int list). EX result_bytes_2::(int list).
  \<lceil>(Pre n missing known_questions)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id593::int. (((0 <= j_id593) & (j_id593 < m)) \<longrightarrow> ((1 <= (Znth j_id593 missing 0)) & ((Znth j_id593 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id594::int. ((known_questions x_id594) \<longrightarrow> ((1 <= x_id594) & (x_id594 <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= m)\<rceil>\<^sub>p &&
  \<lceil>(0 <= unknown)\<rceil>\<^sub>p &&
  \<lceil>(unknown <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= only)\<rceil>\<^sub>p &&
  \<lceil>(only <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions (n + 1) unknown only)\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions (i + 1) out_2 result_bytes_2)\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res (i + 1) result_bytes_2)
  ** (CharArray.undef_seg res (i + 1) (m + 1))))))) \<or>
(
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (m::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((unknown = 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j_id595::int. (((0 <= j_id595) & (j_id595 < m)) \<longrightarrow> ((1 <= (Znth j_id595 missing 0)) & ((Znth j_id595 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id596::int. ((known_questions x_id596) \<longrightarrow> ((1 <= x_id596) & (x_id596 <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  TT && emp ) |-- (  EX out_2::(int list).
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions (i + 1) out_2 (result_bytes @ ((49::int) # ([] :: int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_3 :: "bool" where
  "solver_entail_wit_4_3 \<equiv>
    (
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((unknown ~= 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full res (i + 1) (result_bytes @ ((48::int) # ([] :: int list))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)) |-- (  EX out_2::(int list). EX result_bytes_2::(int list).
  \<lceil>(Pre n missing known_questions)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id599::int. (((0 <= j_id599) & (j_id599 < m)) \<longrightarrow> ((1 <= (Znth j_id599 missing 0)) & ((Znth j_id599 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id600::int. ((known_questions x_id600) \<longrightarrow> ((1 <= x_id600) & (x_id600 <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= m)\<rceil>\<^sub>p &&
  \<lceil>(0 <= unknown)\<rceil>\<^sub>p &&
  \<lceil>(unknown <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= only)\<rceil>\<^sub>p &&
  \<lceil>(only <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions (n + 1) unknown only)\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions (i + 1) out_2 result_bytes_2)\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res (i + 1) result_bytes_2)
  ** (CharArray.undef_seg res (i + 1) (m + 1))))))) \<or>
(
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (m::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((unknown ~= 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j_id601::int. (((0 <= j_id601) & (j_id601 < m)) \<longrightarrow> ((1 <= (Znth j_id601 missing 0)) & ((Znth j_id601 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id602::int. ((known_questions x_id602) \<longrightarrow> ((1 <= x_id602) & (x_id602 <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  TT && emp ) |-- (  EX out_2::(int list).
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions (i + 1) out_2 (result_bytes @ ((48::int) # ([] :: int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_4 :: "bool" where
  "solver_entail_wit_4_4 \<equiv>
    (
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      (((Znth i missing 0) ~= only) \<longrightarrow>
      (unknown = 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full res (i + 1) (result_bytes @ ((48::int) # ([] :: int list))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** (IntArray.full a m missing)
  ** (CharArray.full known (n + 1) known_flags)) |-- (  EX out_2::(int list). EX result_bytes_2::(int list).
  \<lceil>(Pre n missing known_questions)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id605::int. (((0 <= j_id605) & (j_id605 < m)) \<longrightarrow> ((1 <= (Znth j_id605 missing 0)) & ((Znth j_id605 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id606::int. ((known_questions x_id606) \<longrightarrow> ((1 <= x_id606) & (x_id606 <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= m)\<rceil>\<^sub>p &&
  \<lceil>(0 <= unknown)\<rceil>\<^sub>p &&
  \<lceil>(unknown <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= only)\<rceil>\<^sub>p &&
  \<lceil>(only <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions (n + 1) unknown only)\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions (i + 1) out_2 result_bytes_2)\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res (i + 1) result_bytes_2)
  ** (CharArray.undef_seg res (i + 1) (m + 1))))))) \<or>
(
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (m::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      (((Znth i missing 0) ~= only) \<longrightarrow>
      (unknown = 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j_id607::int. (((0 <= j_id607) & (j_id607 < m)) \<longrightarrow> ((1 <= (Znth j_id607 missing 0)) & ((Znth j_id607 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id608::int. ((known_questions x_id608) \<longrightarrow> ((1 <= x_id608) & (x_id608 <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  TT && emp ) |-- (  EX out_2::(int list).
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions (i + 1) out_2 (result_bytes @ ((48::int) # ([] :: int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((i >= m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full res (i + 1) (result_bytes @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)) |-- (  EX out_2::(int list). EX result_bytes_2::(int list).
  \<lceil>(Spec n missing known_questions out_2)\<rceil>\<^sub>p &&
  \<lceil>(ResultStringBridge out_2 result_bytes_2)\<rceil>\<^sub>p
  &&  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res (m + 1) result_bytes_2)))))) \<or>
(
(\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((i >= m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j_id611::int. (((0 <= j_id611) & (j_id611 < m)) \<longrightarrow> ((1 <= (Znth j_id611 missing 0)) & ((Znth j_id611 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id612::int. ((known_questions x_id612) \<longrightarrow> ((1 <= x_id612) & (x_id612 <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full res (i + 1) (result_bytes @ ((0::int) # ([] :: int list))))) |-- (  EX out_2::(int list). EX result_bytes_2::(int list).
  \<lceil>(Spec n missing known_questions out_2)\<rceil>\<^sub>p &&
  \<lceil>(ResultStringBridge out_2 result_bytes_2)\<rceil>\<^sub>p
  &&  (CharArray.full res (m + 1) result_bytes_2))))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (q::int) (unknown::int) (only::int).
      ((q <= n) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < m)) \<longrightarrow> ((1 <= (Znth i missing 0)) & ((Znth i missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (1 <= q) \<longrightarrow>
      (q <= (n + 1)) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= (q - 1)) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions q unknown only) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))) |-- (  \<lceil>(q <= n)\<rceil>\<^sub>p &&
  \<lceil>(Pre n missing known_questions)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id615::int. (((0 <= i_id615) & (i_id615 < m)) \<longrightarrow> ((1 <= (Znth i_id615 missing 0)) & ((Znth i_id615 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id616::int. ((known_questions x_id616) \<longrightarrow> ((1 <= x_id616) & (x_id616 <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(1 <= q)\<rceil>\<^sub>p &&
  \<lceil>(q <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= unknown)\<rceil>\<^sub>p &&
  \<lceil>(unknown <= (q - 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= only)\<rceil>\<^sub>p &&
  \<lceil>(only <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions q unknown only)\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  (store_char (known + (q * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth q known_flags 0))
  ** (CharArray.missing_i known q (0::int) (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.undef_full res (m + 1))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((unknown = 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res i result_bytes)
  ** (CharArray.undef_seg res i (m + 1))) |-- (  \<lceil>(unknown = 1)\<rceil>\<^sub>p &&
  \<lceil>(unknown ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i < m)\<rceil>\<^sub>p &&
  \<lceil>(Pre n missing known_questions)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id619::int. (((0 <= j_id619) & (j_id619 < m)) \<longrightarrow> ((1 <= (Znth j_id619 missing 0)) & ((Znth j_id619 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id620::int. ((known_questions x_id620) \<longrightarrow> ((1 <= x_id620) & (x_id620 <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= m)\<rceil>\<^sub>p &&
  \<lceil>(0 <= unknown)\<rceil>\<^sub>p &&
  \<lceil>(unknown <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= only)\<rceil>\<^sub>p &&
  \<lceil>(only <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions (n + 1) unknown only)\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions i out result_bytes)\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  ((a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i missing 0))
  ** (IntArray.missing_i a i (0::int) m missing)
  ** (CharArray.full known (n + 1) known_flags)
  ** (CharArray.full res i result_bytes)
  ** (CharArray.undef_seg res i (m + 1))))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      (((Znth i missing 0) = only) \<longrightarrow>
      (unknown = 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (IntArray.full a m missing)
  ** (CharArray.full known (n + 1) known_flags)
  ** (CharArray.full res i result_bytes)
  ** (CharArray.undef_seg res i (m + 1))) |-- (  \<lceil>((Znth i missing 0) = only)\<rceil>\<^sub>p &&
  \<lceil>(unknown = 1)\<rceil>\<^sub>p &&
  \<lceil>(unknown ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i < m)\<rceil>\<^sub>p &&
  \<lceil>(Pre n missing known_questions)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id623::int. (((0 <= j_id623) & (j_id623 < m)) \<longrightarrow> ((1 <= (Znth j_id623 missing 0)) & ((Znth j_id623 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id624::int. ((known_questions x_id624) \<longrightarrow> ((1 <= x_id624) & (x_id624 <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= m)\<rceil>\<^sub>p &&
  \<lceil>(0 <= unknown)\<rceil>\<^sub>p &&
  \<lceil>(unknown <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= only)\<rceil>\<^sub>p &&
  \<lceil>(only <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions (n + 1) unknown only)\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions i out result_bytes)\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  (undef_store_char (res + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** (IntArray.full a m missing)
  ** (CharArray.full known (n + 1) known_flags)
  ** (CharArray.full res i result_bytes)))))"

abbreviation solver_partial_solve_wit_4 :: "bool" where
  "solver_partial_solve_wit_4 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((unknown = 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res i result_bytes)
  ** (CharArray.undef_seg res i (m + 1))) |-- (  \<lceil>(unknown = 0)\<rceil>\<^sub>p &&
  \<lceil>(i < m)\<rceil>\<^sub>p &&
  \<lceil>(Pre n missing known_questions)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id627::int. (((0 <= j_id627) & (j_id627 < m)) \<longrightarrow> ((1 <= (Znth j_id627 missing 0)) & ((Znth j_id627 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id628::int. ((known_questions x_id628) \<longrightarrow> ((1 <= x_id628) & (x_id628 <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= m)\<rceil>\<^sub>p &&
  \<lceil>(0 <= unknown)\<rceil>\<^sub>p &&
  \<lceil>(unknown <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= only)\<rceil>\<^sub>p &&
  \<lceil>(only <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions (n + 1) unknown only)\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions i out result_bytes)\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  (undef_store_char (res + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res i result_bytes)))))"

abbreviation solver_partial_solve_wit_5 :: "bool" where
  "solver_partial_solve_wit_5 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((unknown ~= 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res i result_bytes)
  ** (CharArray.undef_seg res i (m + 1))) |-- (  \<lceil>(unknown ~= 1)\<rceil>\<^sub>p &&
  \<lceil>(unknown ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i < m)\<rceil>\<^sub>p &&
  \<lceil>(Pre n missing known_questions)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id631::int. (((0 <= j_id631) & (j_id631 < m)) \<longrightarrow> ((1 <= (Znth j_id631 missing 0)) & ((Znth j_id631 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id632::int. ((known_questions x_id632) \<longrightarrow> ((1 <= x_id632) & (x_id632 <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= m)\<rceil>\<^sub>p &&
  \<lceil>(0 <= unknown)\<rceil>\<^sub>p &&
  \<lceil>(unknown <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= only)\<rceil>\<^sub>p &&
  \<lceil>(only <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions (n + 1) unknown only)\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions i out result_bytes)\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  (undef_store_char (res + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res i result_bytes)))))"

abbreviation solver_partial_solve_wit_6 :: "bool" where
  "solver_partial_solve_wit_6 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      (((Znth i missing 0) ~= only) \<longrightarrow>
      (unknown = 1) \<longrightarrow>
      (unknown ~= 0) \<longrightarrow>
      (i < m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (IntArray.full a m missing)
  ** (CharArray.full known (n + 1) known_flags)
  ** (CharArray.full res i result_bytes)
  ** (CharArray.undef_seg res i (m + 1))) |-- (  \<lceil>((Znth i missing 0) ~= only)\<rceil>\<^sub>p &&
  \<lceil>(unknown = 1)\<rceil>\<^sub>p &&
  \<lceil>(unknown ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i < m)\<rceil>\<^sub>p &&
  \<lceil>(Pre n missing known_questions)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id635::int. (((0 <= j_id635) & (j_id635 < m)) \<longrightarrow> ((1 <= (Znth j_id635 missing 0)) & ((Znth j_id635 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id636::int. ((known_questions x_id636) \<longrightarrow> ((1 <= x_id636) & (x_id636 <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= m)\<rceil>\<^sub>p &&
  \<lceil>(0 <= unknown)\<rceil>\<^sub>p &&
  \<lceil>(unknown <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= only)\<rceil>\<^sub>p &&
  \<lceil>(only <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions (n + 1) unknown only)\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions i out result_bytes)\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  (undef_store_char (res + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg res (i + 1) (m + 1))
  ** (IntArray.full a m missing)
  ** (CharArray.full known (n + 1) known_flags)
  ** (CharArray.full res i result_bytes)))))"

abbreviation solver_partial_solve_wit_7 :: "bool" where
  "solver_partial_solve_wit_7 \<equiv>
    (\<forall> (missing::(int list)) (known_questions::(int => bool)) (known_flags::(int list)) (n::int) (known::int) (a::int) (m::int) (res::int) (out::(int list)) (result_bytes::(int list)) (i::int) (unknown::int) (only::int).
      ((i >= m) \<longrightarrow>
      (Pre n missing known_questions) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 300000) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= n) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < m)) \<longrightarrow> ((1 <= (Znth j missing 0)) & ((Znth j missing 0) <= n)))) \<longrightarrow>
      (\<forall> x::int. ((known_questions x) \<longrightarrow> ((1 <= x) & (x <= n)))) \<longrightarrow>
      (m = (Zlength missing)) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= m) \<longrightarrow>
      (0 <= unknown) \<longrightarrow>
      (unknown <= n) \<longrightarrow>
      (0 <= only) \<longrightarrow>
      (only <= n) \<longrightarrow>
      (UnknownPrefixSummary n known_questions (n + 1) unknown only) \<longrightarrow>
      (ResultPrefix n missing known_questions i out result_bytes) \<longrightarrow>
      (KnownFlagsBridge n known_questions known_flags) \<longrightarrow>
      ((  (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res i result_bytes)
  ** (CharArray.undef_seg res i (m + 1))) |-- (  \<lceil>(i >= m)\<rceil>\<^sub>p &&
  \<lceil>(Pre n missing known_questions)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 300000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id639::int. (((0 <= j_id639) & (j_id639 < m)) \<longrightarrow> ((1 <= (Znth j_id639 missing 0)) & ((Znth j_id639 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id640::int. ((known_questions x_id640) \<longrightarrow> ((1 <= x_id640) & (x_id640 <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= m)\<rceil>\<^sub>p &&
  \<lceil>(0 <= unknown)\<rceil>\<^sub>p &&
  \<lceil>(unknown <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= only)\<rceil>\<^sub>p &&
  \<lceil>(only <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions (n + 1) unknown only)\<rceil>\<^sub>p &&
  \<lceil>(ResultPrefix n missing known_questions i out result_bytes)\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  (undef_store_char (res + (m * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_missing_i res m i (m + 1))
  ** (CharArray.full known (n + 1) known_flags)
  ** (IntArray.full a m missing)
  ** (CharArray.full res i result_bytes)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.undef_missing_i", "IntArray.missing_i", "CharArray.missing_i", "ResultStringBridge", "Spec", "CharArray.undef_seg", "ResultPrefix", "UnknownPrefixSummary", "CharArray.undef_full", "IntArray.full", "CharArray.full", "KnownFlagsBridge", "Zlength", "Pre"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P015_2051C_preparing_for_the_exam_goal_Operations 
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
  and proof_of_solver_safety_wit_19: "solver_safety_wit_19"
  and proof_of_solver_safety_wit_20: "solver_safety_wit_20"
  and proof_of_solver_safety_wit_21: "solver_safety_wit_21"
  and proof_of_solver_safety_wit_22: "solver_safety_wit_22"
  and proof_of_solver_safety_wit_23: "solver_safety_wit_23"
  and proof_of_solver_safety_wit_24: "solver_safety_wit_24"
  and proof_of_solver_safety_wit_25: "solver_safety_wit_25"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_entail_wit_3: "solver_entail_wit_3"
  and proof_of_solver_entail_wit_4_1: "solver_entail_wit_4_1"
  and proof_of_solver_entail_wit_4_2: "solver_entail_wit_4_2"
  and proof_of_solver_entail_wit_4_3: "solver_entail_wit_4_3"
  and proof_of_solver_entail_wit_4_4: "solver_entail_wit_4_4"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"
  and proof_of_solver_partial_solve_wit_4: "solver_partial_solve_wit_4"
  and proof_of_solver_partial_solve_wit_5: "solver_partial_solve_wit_5"
  and proof_of_solver_partial_solve_wit_6: "solver_partial_solve_wit_6"
  and proof_of_solver_partial_solve_wit_7: "solver_partial_solve_wit_7"

end
