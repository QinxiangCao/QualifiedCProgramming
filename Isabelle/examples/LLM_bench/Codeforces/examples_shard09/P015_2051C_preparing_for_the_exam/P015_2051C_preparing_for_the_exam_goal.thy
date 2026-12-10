theory P015_2051C_preparing_for_the_exam_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P015_2051C_preparing_for_the_exam_lib"
begin

named_theorems P015_2051C_preparing_for_the_exam_goal_vc_proofs "Primary VC proofs"

locale P015_2051C_preparing_for_the_exam_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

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
      ((  (&(''only'') # INT |->_)
  ** (&(''unknown'') # INT |-> 0)
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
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
      ((  (&(''unknown'') # INT |->_)
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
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
      ((  (&(''q'') # INT |->_)
  ** (&(''only'') # INT |-> 0)
  ** (&(''unknown'') # INT |-> 0)
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''q'') # INT |-> q)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''q'') # INT |-> q)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''q'') # INT |-> q)
  ** (&(''unknown'') # INT |-> (unknown + 1))
  ** (&(''only'') # INT |-> q)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''q'') # INT |-> q)
  ** (&(''unknown'') # INT |-> (unknown + 1))
  ** (&(''only'') # INT |-> q)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''q'') # INT |-> q)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''q'') # INT |-> q)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
      ((  (&(''i'') # INT |->_)
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''i'') # INT |-> i)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''i'') # INT |-> i)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''i'') # INT |-> i)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''i'') # INT |-> i)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''i'') # INT |-> i)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''i'') # INT |-> i)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''i'') # INT |-> i)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''i'') # INT |-> i)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
      ((  (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''i'') # INT |-> i)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
      ((  (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''i'') # INT |-> i)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''i'') # INT |-> i)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
      ((  (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''i'') # INT |-> i)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
      ((  (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''i'') # INT |-> i)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
  ** (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''i'') # INT |-> i)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
      ((  (&(''n'') # INT |-> n)
  ** (&(''known'') # PTR |-> known)
  ** (&(''a'') # PTR |-> a)
  ** (&(''m'') # INT |-> m)
  ** (&(''res'') # PTR |-> res)
  ** (&(''unknown'') # INT |-> unknown)
  ** (&(''only'') # INT |-> only)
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
  \<lceil>(\<forall> i_id508::int. (((0 <= i_id508) & (i_id508 < m)) \<longrightarrow> ((1 <= (Znth i_id508 missing 0)) & ((Znth i_id508 missing 0) <= n))))\<rceil>\<^sub>p &&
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
      (\<forall> i_id510::int. (((0 <= i_id510) & (i_id510 < m)) \<longrightarrow> ((1 <= (Znth i_id510 missing 0)) & ((Znth i_id510 missing 0) <= n)))) \<longrightarrow>
      (\<forall> q_id511::int. ((known_questions q_id511) \<longrightarrow> ((1 <= q_id511) & (q_id511 <= n)))) \<longrightarrow>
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
  \<lceil>(\<forall> i_id516::int. (((0 <= i_id516) & (i_id516 < m)) \<longrightarrow> ((1 <= (Znth i_id516 missing 0)) & ((Znth i_id516 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id517::int. ((known_questions x_id517) \<longrightarrow> ((1 <= x_id517) & (x_id517 <= n))))\<rceil>\<^sub>p &&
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
      (\<forall> i_id518::int. (((0 <= i_id518) & (i_id518 < m)) \<longrightarrow> ((1 <= (Znth i_id518 missing 0)) & ((Znth i_id518 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id519::int. ((known_questions x_id519) \<longrightarrow> ((1 <= x_id519) & (x_id519 <= n)))) \<longrightarrow>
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
  \<lceil>(\<forall> i_id524::int. (((0 <= i_id524) & (i_id524 < m)) \<longrightarrow> ((1 <= (Znth i_id524 missing 0)) & ((Znth i_id524 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id525::int. ((known_questions x_id525) \<longrightarrow> ((1 <= x_id525) & (x_id525 <= n))))\<rceil>\<^sub>p &&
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
      (\<forall> i_id526::int. (((0 <= i_id526) & (i_id526 < m)) \<longrightarrow> ((1 <= (Znth i_id526 missing 0)) & ((Znth i_id526 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id527::int. ((known_questions x_id527) \<longrightarrow> ((1 <= x_id527) & (x_id527 <= n)))) \<longrightarrow>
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
  \<lceil>(\<forall> x_id533::int. ((known_questions x_id533) \<longrightarrow> ((1 <= x_id533) & (x_id533 <= n))))\<rceil>\<^sub>p &&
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
      (\<forall> i_id534::int. (((0 <= i_id534) & (i_id534 < m)) \<longrightarrow> ((1 <= (Znth i_id534 missing 0)) & ((Znth i_id534 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id535::int. ((known_questions x_id535) \<longrightarrow> ((1 <= x_id535) & (x_id535 <= n)))) \<longrightarrow>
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
  \<lceil>(\<forall> j_id538::int. (((0 <= j_id538) & (j_id538 < m)) \<longrightarrow> ((1 <= (Znth j_id538 missing 0)) & ((Znth j_id538 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id539::int. ((known_questions x_id539) \<longrightarrow> ((1 <= x_id539) & (x_id539 <= n))))\<rceil>\<^sub>p &&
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
      (\<forall> j_id540::int. (((0 <= j_id540) & (j_id540 < m)) \<longrightarrow> ((1 <= (Znth j_id540 missing 0)) & ((Znth j_id540 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id541::int. ((known_questions x_id541) \<longrightarrow> ((1 <= x_id541) & (x_id541 <= n)))) \<longrightarrow>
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
  \<lceil>(\<forall> j_id544::int. (((0 <= j_id544) & (j_id544 < m)) \<longrightarrow> ((1 <= (Znth j_id544 missing 0)) & ((Znth j_id544 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id545::int. ((known_questions x_id545) \<longrightarrow> ((1 <= x_id545) & (x_id545 <= n))))\<rceil>\<^sub>p &&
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
      (\<forall> j_id546::int. (((0 <= j_id546) & (j_id546 < m)) \<longrightarrow> ((1 <= (Znth j_id546 missing 0)) & ((Znth j_id546 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id547::int. ((known_questions x_id547) \<longrightarrow> ((1 <= x_id547) & (x_id547 <= n)))) \<longrightarrow>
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
  \<lceil>(\<forall> j_id550::int. (((0 <= j_id550) & (j_id550 < m)) \<longrightarrow> ((1 <= (Znth j_id550 missing 0)) & ((Znth j_id550 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id551::int. ((known_questions x_id551) \<longrightarrow> ((1 <= x_id551) & (x_id551 <= n))))\<rceil>\<^sub>p &&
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
      (\<forall> j_id552::int. (((0 <= j_id552) & (j_id552 < m)) \<longrightarrow> ((1 <= (Znth j_id552 missing 0)) & ((Znth j_id552 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id553::int. ((known_questions x_id553) \<longrightarrow> ((1 <= x_id553) & (x_id553 <= n)))) \<longrightarrow>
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
  \<lceil>(\<forall> j_id556::int. (((0 <= j_id556) & (j_id556 < m)) \<longrightarrow> ((1 <= (Znth j_id556 missing 0)) & ((Znth j_id556 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id557::int. ((known_questions x_id557) \<longrightarrow> ((1 <= x_id557) & (x_id557 <= n))))\<rceil>\<^sub>p &&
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
      (\<forall> j_id558::int. (((0 <= j_id558) & (j_id558 < m)) \<longrightarrow> ((1 <= (Znth j_id558 missing 0)) & ((Znth j_id558 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id559::int. ((known_questions x_id559) \<longrightarrow> ((1 <= x_id559) & (x_id559 <= n)))) \<longrightarrow>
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
      (\<forall> j_id562::int. (((0 <= j_id562) & (j_id562 < m)) \<longrightarrow> ((1 <= (Znth j_id562 missing 0)) & ((Znth j_id562 missing 0) <= n)))) \<longrightarrow>
      (\<forall> x_id563::int. ((known_questions x_id563) \<longrightarrow> ((1 <= x_id563) & (x_id563 <= n)))) \<longrightarrow>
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
  \<lceil>(\<forall> i_id566::int. (((0 <= i_id566) & (i_id566 < m)) \<longrightarrow> ((1 <= (Znth i_id566 missing 0)) & ((Znth i_id566 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id567::int. ((known_questions x_id567) \<longrightarrow> ((1 <= x_id567) & (x_id567 <= n))))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength missing))\<rceil>\<^sub>p &&
  \<lceil>(1 <= q)\<rceil>\<^sub>p &&
  \<lceil>(q <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= unknown)\<rceil>\<^sub>p &&
  \<lceil>(unknown <= (q - 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= only)\<rceil>\<^sub>p &&
  \<lceil>(only <= n)\<rceil>\<^sub>p &&
  \<lceil>(UnknownPrefixSummary n known_questions q unknown only)\<rceil>\<^sub>p &&
  \<lceil>(KnownFlagsBridge n known_questions known_flags)\<rceil>\<^sub>p
  &&  (store_char (known + (q * sizeof(CHAR))) (Znth q known_flags 0))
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
  \<lceil>(\<forall> j_id570::int. (((0 <= j_id570) & (j_id570 < m)) \<longrightarrow> ((1 <= (Znth j_id570 missing 0)) & ((Znth j_id570 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id571::int. ((known_questions x_id571) \<longrightarrow> ((1 <= x_id571) & (x_id571 <= n))))\<rceil>\<^sub>p &&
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
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i missing 0))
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
  \<lceil>(\<forall> j_id574::int. (((0 <= j_id574) & (j_id574 < m)) \<longrightarrow> ((1 <= (Znth j_id574 missing 0)) & ((Znth j_id574 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id575::int. ((known_questions x_id575) \<longrightarrow> ((1 <= x_id575) & (x_id575 <= n))))\<rceil>\<^sub>p &&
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
  &&  (undef_store_char (res + (i * sizeof(CHAR))))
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
  \<lceil>(\<forall> j_id578::int. (((0 <= j_id578) & (j_id578 < m)) \<longrightarrow> ((1 <= (Znth j_id578 missing 0)) & ((Znth j_id578 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id579::int. ((known_questions x_id579) \<longrightarrow> ((1 <= x_id579) & (x_id579 <= n))))\<rceil>\<^sub>p &&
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
  &&  (undef_store_char (res + (i * sizeof(CHAR))))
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
  \<lceil>(\<forall> j_id582::int. (((0 <= j_id582) & (j_id582 < m)) \<longrightarrow> ((1 <= (Znth j_id582 missing 0)) & ((Znth j_id582 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id583::int. ((known_questions x_id583) \<longrightarrow> ((1 <= x_id583) & (x_id583 <= n))))\<rceil>\<^sub>p &&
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
  &&  (undef_store_char (res + (i * sizeof(CHAR))))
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
  \<lceil>(\<forall> j_id586::int. (((0 <= j_id586) & (j_id586 < m)) \<longrightarrow> ((1 <= (Znth j_id586 missing 0)) & ((Znth j_id586 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id587::int. ((known_questions x_id587) \<longrightarrow> ((1 <= x_id587) & (x_id587 <= n))))\<rceil>\<^sub>p &&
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
  &&  (undef_store_char (res + (i * sizeof(CHAR))))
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
  \<lceil>(\<forall> j_id590::int. (((0 <= j_id590) & (j_id590 < m)) \<longrightarrow> ((1 <= (Znth j_id590 missing 0)) & ((Znth j_id590 missing 0) <= n))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id591::int. ((known_questions x_id591) \<longrightarrow> ((1 <= x_id591) & (x_id591 <= n))))\<rceil>\<^sub>p &&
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
  &&  (undef_store_char (res + (m * sizeof(CHAR))))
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
