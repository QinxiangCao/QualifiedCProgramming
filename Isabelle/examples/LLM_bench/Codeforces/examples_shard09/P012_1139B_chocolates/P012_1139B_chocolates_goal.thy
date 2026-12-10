theory P012_1139B_chocolates_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P012_1139B_chocolates_lib"
begin

named_theorems P012_1139B_chocolates_goal_vc_proofs "Primary VC proofs"

locale P012_1139B_chocolates_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i values 0)) & ((Znth i values 0) <= 1000000000)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((  (undef_store_int64 &(''prev''))
  ** (store_int64 &(''total'') 0)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (IntArray.full a n values)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i values 0)) & ((Znth i values 0) <= 1000000000)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((  (undef_store_int64 &(''total''))
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (IntArray.full a n values)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i values 0)) & ((Znth i values 0) <= 1000000000)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (store_int64 &(''prev'') 0)
  ** (store_int64 &(''total'') 0)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (IntArray.full a n values)) |-- (  \<lceil>((n - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (n - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i values 0)) & ((Znth i values 0) <= 1000000000)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (store_int64 &(''prev'') 0)
  ** (store_int64 &(''total'') 0)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (IntArray.full a n values)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      ((1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') total)
  ** (store_int64 &(''prev'') prev)
  ** (IntArray.full a n values)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      ((i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (undef_store_int64 &(''take''))
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') total)
  ** (store_int64 &(''prev'') prev)
  ** (IntArray.full a n values)) |-- (  \<lceil>((n - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (n - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      ((i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (undef_store_int64 &(''take''))
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') total)
  ** (store_int64 &(''prev'') prev)
  ** (IntArray.full a n values)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      ((i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (undef_store_int64 &(''take''))
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') total)
  ** (store_int64 &(''prev'') prev)
  ** (IntArray.full a n values)) |-- (  \<lceil>((prev - 1) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (prev - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      ((i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (undef_store_int64 &(''take''))
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') total)
  ** (store_int64 &(''prev'') prev)
  ** (IntArray.full a n values)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) > (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 &(''take'') (Znth i values 0))
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') total)
  ** (store_int64 &(''prev'') prev)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) <= (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 &(''take'') (prev - 1))
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') total)
  ** (store_int64 &(''prev'') prev)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((Znth i values 0) < 0) \<longrightarrow>
      ((prev - 1) > (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 &(''take'') (Znth i values 0))
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') total)
  ** (store_int64 &(''prev'') prev)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) < 0) \<longrightarrow>
      ((prev - 1) <= (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 &(''take'') (prev - 1))
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') total)
  ** (store_int64 &(''prev'') prev)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      ((i = (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 &(''take'') (Znth i values 0))
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') total)
  ** (store_int64 &(''prev'') prev)) |-- (  \<lceil>((total + (Znth i values 0)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (total + (Znth i values 0)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_15 :: "bool" where
  "solver_safety_wit_15 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((Znth i values 0) < 0) \<longrightarrow>
      ((prev - 1) > (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 &(''take'') 0)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') total)
  ** (store_int64 &(''prev'') prev)) |-- (  \<lceil>((total + 0) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (total + 0))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16 :: "bool" where
  "solver_safety_wit_16 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) < 0) \<longrightarrow>
      ((prev - 1) <= (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 &(''take'') 0)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') total)
  ** (store_int64 &(''prev'') prev)) |-- (  \<lceil>((total + 0) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (total + 0))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_17 :: "bool" where
  "solver_safety_wit_17 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((Znth i values 0) >= 0) \<longrightarrow>
      ((prev - 1) > (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 &(''take'') (Znth i values 0))
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') total)
  ** (store_int64 &(''prev'') prev)) |-- (  \<lceil>((total + (Znth i values 0)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (total + (Znth i values 0)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_18 :: "bool" where
  "solver_safety_wit_18 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) >= 0) \<longrightarrow>
      ((prev - 1) <= (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (store_int64 &(''take'') (prev - 1))
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') total)
  ** (store_int64 &(''prev'') prev)) |-- (  \<lceil>((total + (prev - 1)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (total + (prev - 1)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_19 :: "bool" where
  "solver_safety_wit_19 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      ((i = (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') (total + (Znth i values 0)))
  ** (store_int64 &(''prev'') (Znth i values 0))) |-- (  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_20 :: "bool" where
  "solver_safety_wit_20 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      ((i = (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') (total + (Znth i values 0)))
  ** (store_int64 &(''prev'') (Znth i values 0))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_21 :: "bool" where
  "solver_safety_wit_21 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((Znth i values 0) < 0) \<longrightarrow>
      ((prev - 1) > (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') (total + 0))
  ** (store_int64 &(''prev'') 0)) |-- (  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_22 :: "bool" where
  "solver_safety_wit_22 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((Znth i values 0) < 0) \<longrightarrow>
      ((prev - 1) > (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') (total + 0))
  ** (store_int64 &(''prev'') 0)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_23 :: "bool" where
  "solver_safety_wit_23 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) < 0) \<longrightarrow>
      ((prev - 1) <= (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') (total + 0))
  ** (store_int64 &(''prev'') 0)) |-- (  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_24 :: "bool" where
  "solver_safety_wit_24 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) < 0) \<longrightarrow>
      ((prev - 1) <= (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') (total + 0))
  ** (store_int64 &(''prev'') 0)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_25 :: "bool" where
  "solver_safety_wit_25 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((Znth i values 0) >= 0) \<longrightarrow>
      ((prev - 1) > (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') (total + (Znth i values 0)))
  ** (store_int64 &(''prev'') (Znth i values 0))) |-- (  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_26 :: "bool" where
  "solver_safety_wit_26 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((Znth i values 0) >= 0) \<longrightarrow>
      ((prev - 1) > (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') (total + (Znth i values 0)))
  ** (store_int64 &(''prev'') (Znth i values 0))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_27 :: "bool" where
  "solver_safety_wit_27 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) >= 0) \<longrightarrow>
      ((prev - 1) <= (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') (total + (prev - 1)))
  ** (store_int64 &(''prev'') (prev - 1))) |-- (  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_28 :: "bool" where
  "solver_safety_wit_28 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) >= 0) \<longrightarrow>
      ((prev - 1) <= (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''total'') (total + (prev - 1)))
  ** (store_int64 &(''prev'') (prev - 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i values 0)) & ((Znth i values 0) <= 1000000000)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((  (IntArray.full a n values)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>((-1) <= (n - 1))\<rceil>\<^sub>p &&
  \<lceil>((n - 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (((n - (n - 1)) - 1) * 1000000000))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(SuffixDominantState values ((n - 1) + 1) (0::int) (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)))))) \<or>
(
(\<forall> (values::(int list)) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> i_id443::int. (((0 <= i_id443) & (i_id443 < n)) \<longrightarrow> ((1 <= (Znth i_id443 values 0)) & ((Znth i_id443 values 0) <= 1000000000)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SuffixDominantState values ((n - 1) + 1) (0::int) (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i values 0)) & ((Znth i values 0) <= 1000000000)))) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (SuffixDominantState values ((n - 1) + 1) (0::int) (0::int))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      ((i = (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id446::int. (((0 <= k_id446) & (k_id446 < n)) \<longrightarrow> ((1 <= (Znth k_id446 values 0)) & ((Znth k_id446 values 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>((-1) <= (i - 1))\<rceil>\<^sub>p &&
  \<lceil>((i - 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (total + (Znth i values 0)))\<rceil>\<^sub>p &&
  \<lceil>((total + (Znth i values 0)) <= (((n - (i - 1)) - 1) * 1000000000))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth i values 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth i values 0) <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(SuffixDominantState values ((i - 1) + 1) (total + (Znth i values 0)) (Znth i values 0))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (i::int) (total::int) (prev::int).
      ((i = (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k_id447::int. (((0 <= k_id447) & (k_id447 < n)) \<longrightarrow> ((1 <= (Znth k_id447 values 0)) & ((Znth k_id447 values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SuffixDominantState values (((n - 1) - 1) + 1) (total + (Znth (n - 1) values 0)) (Znth (n - 1) values 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_1_split_goal_1 :: "bool" where
  "solver_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int) (i::int) (total::int) (prev::int).
      ((i = (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      (SuffixDominantState values (((n - 1) - 1) + 1) (total + (Znth (n - 1) values 0)) (Znth (n - 1) values 0))))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((Znth i values 0) < 0) \<longrightarrow>
      ((prev - 1) > (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id450::int. (((0 <= k_id450) & (k_id450 < n)) \<longrightarrow> ((1 <= (Znth k_id450 values 0)) & ((Znth k_id450 values 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>((-1) <= (i - 1))\<rceil>\<^sub>p &&
  \<lceil>((i - 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (total + 0))\<rceil>\<^sub>p &&
  \<lceil>((total + 0) <= (((n - (i - 1)) - 1) * 1000000000))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(SuffixDominantState values ((i - 1) + 1) (total + 0) (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (i::int) (total::int) (prev::int).
      (((Znth i values 0) < 0) \<longrightarrow>
      ((prev - 1) > (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k_id451::int. (((0 <= k_id451) & (k_id451 < n)) \<longrightarrow> ((1 <= (Znth k_id451 values 0)) & ((Znth k_id451 values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SuffixDominantState values ((i - 1) + 1) (total + 0) (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int) (i::int) (total::int) (prev::int).
      (((Znth i values 0) < 0) \<longrightarrow>
      ((prev - 1) > (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      (SuffixDominantState values ((i - 1) + 1) (total + 0) (0::int))))"

abbreviation solver_entail_wit_2_3 :: "bool" where
  "solver_entail_wit_2_3 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) < 0) \<longrightarrow>
      ((prev - 1) <= (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id454::int. (((0 <= k_id454) & (k_id454 < n)) \<longrightarrow> ((1 <= (Znth k_id454 values 0)) & ((Znth k_id454 values 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>((-1) <= (i - 1))\<rceil>\<^sub>p &&
  \<lceil>((i - 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (total + 0))\<rceil>\<^sub>p &&
  \<lceil>((total + 0) <= (((n - (i - 1)) - 1) * 1000000000))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(SuffixDominantState values ((i - 1) + 1) (total + 0) (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) < 0) \<longrightarrow>
      ((prev - 1) <= (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k_id455::int. (((0 <= k_id455) & (k_id455 < n)) \<longrightarrow> ((1 <= (Znth k_id455 values 0)) & ((Znth k_id455 values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SuffixDominantState values ((i - 1) + 1) (total + 0) (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_3_split_goal_1 :: "bool" where
  "solver_entail_wit_2_3_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) < 0) \<longrightarrow>
      ((prev - 1) <= (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      (SuffixDominantState values ((i - 1) + 1) (total + 0) (0::int))))"

abbreviation solver_entail_wit_2_4 :: "bool" where
  "solver_entail_wit_2_4 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((Znth i values 0) >= 0) \<longrightarrow>
      ((prev - 1) > (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id458::int. (((0 <= k_id458) & (k_id458 < n)) \<longrightarrow> ((1 <= (Znth k_id458 values 0)) & ((Znth k_id458 values 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>((-1) <= (i - 1))\<rceil>\<^sub>p &&
  \<lceil>((i - 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (total + (Znth i values 0)))\<rceil>\<^sub>p &&
  \<lceil>((total + (Znth i values 0)) <= (((n - (i - 1)) - 1) * 1000000000))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Znth i values 0))\<rceil>\<^sub>p &&
  \<lceil>((Znth i values 0) <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(SuffixDominantState values ((i - 1) + 1) (total + (Znth i values 0)) (Znth i values 0))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (i::int) (total::int) (prev::int).
      (((Znth i values 0) >= 0) \<longrightarrow>
      ((prev - 1) > (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k_id459::int. (((0 <= k_id459) & (k_id459 < n)) \<longrightarrow> ((1 <= (Znth k_id459 values 0)) & ((Znth k_id459 values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SuffixDominantState values ((i - 1) + 1) (total + (Znth i values 0)) (Znth i values 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_4_split_goal_1 :: "bool" where
  "solver_entail_wit_2_4_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int) (i::int) (total::int) (prev::int).
      (((Znth i values 0) >= 0) \<longrightarrow>
      ((prev - 1) > (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      (SuffixDominantState values ((i - 1) + 1) (total + (Znth i values 0)) (Znth i values 0))))"

abbreviation solver_entail_wit_2_5 :: "bool" where
  "solver_entail_wit_2_5 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) >= 0) \<longrightarrow>
      ((prev - 1) <= (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id462::int. (((0 <= k_id462) & (k_id462 < n)) \<longrightarrow> ((1 <= (Znth k_id462 values 0)) & ((Znth k_id462 values 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>((-1) <= (i - 1))\<rceil>\<^sub>p &&
  \<lceil>((i - 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (total + (prev - 1)))\<rceil>\<^sub>p &&
  \<lceil>((total + (prev - 1)) <= (((n - (i - 1)) - 1) * 1000000000))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (prev - 1))\<rceil>\<^sub>p &&
  \<lceil>((prev - 1) <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(SuffixDominantState values ((i - 1) + 1) (total + (prev - 1)) (prev - 1))\<rceil>\<^sub>p
  &&  (IntArray.full a n values)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) >= 0) \<longrightarrow>
      ((prev - 1) <= (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k_id463::int. (((0 <= k_id463) & (k_id463 < n)) \<longrightarrow> ((1 <= (Znth k_id463 values 0)) & ((Znth k_id463 values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(SuffixDominantState values ((i - 1) + 1) (total + (prev - 1)) (prev - 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_5_split_goal_1 :: "bool" where
  "solver_entail_wit_2_5_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) >= 0) \<longrightarrow>
      ((prev - 1) <= (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      (SuffixDominantState values ((i - 1) + 1) (total + (prev - 1)) (prev - 1))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      ((i < 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)) |-- (  \<lceil>(Spec values total)\<rceil>\<^sub>p
  &&  (IntArray.full a n values)))))) \<or>
(
(\<forall> (values::(int list)) (n::int) (i::int) (total::int) (prev::int).
      ((i < 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k_id466::int. (((0 <= k_id466) & (k_id466 < n)) \<longrightarrow> ((1 <= (Znth k_id466 values 0)) & ((Znth k_id466 values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec values total)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (values::(int list)) (n::int) (i::int) (total::int) (prev::int).
      ((i < 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      (Spec values total)))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      ((i = (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)) |-- (  \<lceil>(i = (n - 1))\<rceil>\<^sub>p &&
  \<lceil>(i >= 0)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id469::int. (((0 <= k_id469) & (k_id469 < n)) \<longrightarrow> ((1 <= (Znth k_id469 values 0)) & ((Znth k_id469 values 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>((-1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= total)\<rceil>\<^sub>p &&
  \<lceil>(total <= (((n - i) - 1) * 1000000000))\<rceil>\<^sub>p &&
  \<lceil>(0 <= prev)\<rceil>\<^sub>p &&
  \<lceil>(prev <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(SuffixDominantState values (i + 1) total prev)\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i values 0))
  ** (IntArray.missing_i a i (0::int) n values)))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      ((i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)) |-- (  \<lceil>(i ~= (n - 1))\<rceil>\<^sub>p &&
  \<lceil>(i >= 0)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id471::int. (((0 <= k_id471) & (k_id471 < n)) \<longrightarrow> ((1 <= (Znth k_id471 values 0)) & ((Znth k_id471 values 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>((-1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= total)\<rceil>\<^sub>p &&
  \<lceil>(total <= (((n - i) - 1) * 1000000000))\<rceil>\<^sub>p &&
  \<lceil>(0 <= prev)\<rceil>\<^sub>p &&
  \<lceil>(prev <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(SuffixDominantState values (i + 1) total prev)\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i values 0))
  ** (IntArray.missing_i a i (0::int) n values)))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (values::(int list)) (a::int) (n::int) (i::int) (total::int) (prev::int).
      (((prev - 1) > (Znth i values 0)) \<longrightarrow>
      (i ~= (n - 1)) \<longrightarrow>
      (i >= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 200000) \<longrightarrow>
      (n = (Zlength values)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((1 <= (Znth k values 0)) & ((Znth k values 0) <= 1000000000)))) \<longrightarrow>
      ((-1) <= i) \<longrightarrow>
      (i < n) \<longrightarrow>
      (0 <= total) \<longrightarrow>
      (total <= (((n - i) - 1) * 1000000000)) \<longrightarrow>
      (0 <= prev) \<longrightarrow>
      (prev <= 1000000000) \<longrightarrow>
      (SuffixDominantState values (i + 1) total prev) \<longrightarrow>
      ((  (IntArray.full a n values)) |-- (  \<lceil>((prev - 1) > (Znth i values 0))\<rceil>\<^sub>p &&
  \<lceil>(i ~= (n - 1))\<rceil>\<^sub>p &&
  \<lceil>(i >= 0)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 200000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength values))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id473::int. (((0 <= k_id473) & (k_id473 < n)) \<longrightarrow> ((1 <= (Znth k_id473 values 0)) & ((Znth k_id473 values 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>((-1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= total)\<rceil>\<^sub>p &&
  \<lceil>(total <= (((n - i) - 1) * 1000000000))\<rceil>\<^sub>p &&
  \<lceil>(0 <= prev)\<rceil>\<^sub>p &&
  \<lceil>(prev <= 1000000000)\<rceil>\<^sub>p &&
  \<lceil>(SuffixDominantState values (i + 1) total prev)\<rceil>\<^sub>p
  &&  ((a + (i * sizeof(INT))) # INT |-> (Znth i values 0))
  ** (IntArray.missing_i a i (0::int) n values)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "Spec", "SuffixDominantState", "IntArray.full", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P012_1139B_chocolates_goal_Operations 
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
  and proof_of_solver_safety_wit_26: "solver_safety_wit_26"
  and proof_of_solver_safety_wit_27: "solver_safety_wit_27"
  and proof_of_solver_safety_wit_28: "solver_safety_wit_28"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_entail_wit_2_3: "solver_entail_wit_2_3"
  and proof_of_solver_entail_wit_2_4: "solver_entail_wit_2_4"
  and proof_of_solver_entail_wit_2_5: "solver_entail_wit_2_5"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"

end
