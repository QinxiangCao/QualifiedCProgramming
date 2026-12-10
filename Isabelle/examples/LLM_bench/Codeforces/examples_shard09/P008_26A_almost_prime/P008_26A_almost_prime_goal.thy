theory P008_26A_almost_prime_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P008_26A_almost_prime_lib"
begin

named_theorems P008_26A_almost_prime_goal_vc_proofs "Primary VC proofs"

locale P008_26A_almost_prime_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

local_setup \<open>Printer_External_Syntax.bind [("In", "List.ListMem"), ("NoDup", "List.distinct")]\<close>

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((  (&(''p'') # INT |->_)
  ** (IntArray.full &(''ndiv'') (3005::int) (repeat_Z (0::int) (3005::int) :: (int list)))
  ** (&(''n'') # INT |-> n)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (p::int).
      ((p <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= (n + 1)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id457::int. (((((2 <= q_id457) & (q_id457 < p)) & (\<forall> a_id458::int. (\<forall> b_id459::int. (((2 <= a_id458) & (q_id457 = (a_id458 * b_id459))) \<longrightarrow> (q_id457 <= a_id458))))) & (\<exists> k_id460::int. ((1 <= k_id460) & (x = (q_id457 * k_id460))))) \<longrightarrow> (In q_id457 ps)))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)
  ** (&(''n'') # INT |-> n)
  ** (&(''p'') # INT |-> p)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (t::int) (p::int) (m::int).
      ((m <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (p = (a * b))) \<longrightarrow> (p <= a)))) \<longrightarrow>
      (p <= m) \<longrightarrow>
      (m <= (n + p)) \<longrightarrow>
      (1 <= t) \<longrightarrow>
      (m = (p * t)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id466::int. (\<forall> b_id467::int. (((2 <= a_id466) & (q = (a_id466 * b_id467))) \<longrightarrow> (q <= a_id466))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id469::int. (((((2 <= q_id469) & (\<forall> a_id470::int. (\<forall> b_id471::int. (((2 <= a_id470) & (q_id469 = (a_id470 * b_id471))) \<longrightarrow> (q_id469 <= a_id470))))) & (\<exists> k_id472::int. ((1 <= k_id472) & (x = (q_id469 * k_id472))))) & ((q_id469 < p) | ((q_id469 = p) & (x < m)))) \<longrightarrow> (In q_id469 ps)))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) (replace_Znth m ((Znth m counts 0) + 1) counts :: (int list)))
  ** (&(''n'') # INT |-> n)
  ** (&(''p'') # INT |-> p)
  ** (&(''m'') # INT |-> m)) |-- (  \<lceil>((m + p) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (m + p))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (t::int) (p::int) (m::int).
      ((m <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (p = (a * b))) \<longrightarrow> (p <= a)))) \<longrightarrow>
      (p <= m) \<longrightarrow>
      (m <= (n + p)) \<longrightarrow>
      (1 <= t) \<longrightarrow>
      (m = (p * t)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id478::int. (\<forall> b_id479::int. (((2 <= a_id478) & (q = (a_id478 * b_id479))) \<longrightarrow> (q <= a_id478))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id481::int. (((((2 <= q_id481) & (\<forall> a_id482::int. (\<forall> b_id483::int. (((2 <= a_id482) & (q_id481 = (a_id482 * b_id483))) \<longrightarrow> (q_id481 <= a_id482))))) & (\<exists> k_id484::int. ((1 <= k_id484) & (x = (q_id481 * k_id484))))) & ((q_id481 < p) | ((q_id481 = p) & (x < m)))) \<longrightarrow> (In q_id481 ps)))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)
  ** (&(''n'') # INT |-> n)
  ** (&(''p'') # INT |-> p)
  ** (&(''m'') # INT |-> m)) |-- (  \<lceil>(((Znth m counts 0) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth m counts 0) + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (t::int) (p::int) (m::int).
      ((m <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (p = (a * b))) \<longrightarrow> (p <= a)))) \<longrightarrow>
      (p <= m) \<longrightarrow>
      (m <= (n + p)) \<longrightarrow>
      (1 <= t) \<longrightarrow>
      (m = (p * t)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id490::int. (\<forall> b_id491::int. (((2 <= a_id490) & (q = (a_id490 * b_id491))) \<longrightarrow> (q <= a_id490))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id493::int. (((((2 <= q_id493) & (\<forall> a_id494::int. (\<forall> b_id495::int. (((2 <= a_id494) & (q_id493 = (a_id494 * b_id495))) \<longrightarrow> (q_id493 <= a_id494))))) & (\<exists> k_id496::int. ((1 <= k_id496) & (x = (q_id493 * k_id496))))) & ((q_id493 < p) | ((q_id493 = p) & (x < m)))) \<longrightarrow> (In q_id493 ps)))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)
  ** (&(''n'') # INT |-> n)
  ** (&(''p'') # INT |-> p)
  ** (&(''m'') # INT |-> m)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (t::int) (p::int) (m::int).
      ((m > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (p = (a * b))) \<longrightarrow> (p <= a)))) \<longrightarrow>
      (p <= m) \<longrightarrow>
      (m <= (n + p)) \<longrightarrow>
      (1 <= t) \<longrightarrow>
      (m = (p * t)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id502::int. (\<forall> b_id503::int. (((2 <= a_id502) & (q = (a_id502 * b_id503))) \<longrightarrow> (q <= a_id502))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id505::int. (((((2 <= q_id505) & (\<forall> a_id506::int. (\<forall> b_id507::int. (((2 <= a_id506) & (q_id505 = (a_id506 * b_id507))) \<longrightarrow> (q_id505 <= a_id506))))) & (\<exists> k_id508::int. ((1 <= k_id508) & (x = (q_id505 * k_id508))))) & ((q_id505 < p) | ((q_id505 = p) & (x < m)))) \<longrightarrow> (In q_id505 ps)))))))) \<longrightarrow>
      ((  (&(''n'') # INT |-> n)
  ** (&(''p'') # INT |-> p)
  ** (IntArray.full &(''ndiv'') (3005::int) counts)) |-- (  \<lceil>((p + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (p + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (t::int) (p::int) (m::int).
      ((m > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (p = (a * b))) \<longrightarrow> (p <= a)))) \<longrightarrow>
      (p <= m) \<longrightarrow>
      (m <= (n + p)) \<longrightarrow>
      (1 <= t) \<longrightarrow>
      (m = (p * t)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id514::int. (\<forall> b_id515::int. (((2 <= a_id514) & (q = (a_id514 * b_id515))) \<longrightarrow> (q <= a_id514))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id517::int. (((((2 <= q_id517) & (\<forall> a_id518::int. (\<forall> b_id519::int. (((2 <= a_id518) & (q_id517 = (a_id518 * b_id519))) \<longrightarrow> (q_id517 <= a_id518))))) & (\<exists> k_id520::int. ((1 <= k_id520) & (x = (q_id517 * k_id520))))) & ((q_id517 < p) | ((q_id517 = p) & (x < m)))) \<longrightarrow> (In q_id517 ps)))))))) \<longrightarrow>
      ((  (&(''n'') # INT |-> n)
  ** (&(''p'') # INT |-> p)
  ** (IntArray.full &(''ndiv'') (3005::int) counts)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (p::int).
      (((Znth p counts 0) ~= 0) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= (n + 1)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id527::int. (((((2 <= q_id527) & (q_id527 < p)) & (\<forall> a_id528::int. (\<forall> b_id529::int. (((2 <= a_id528) & (q_id527 = (a_id528 * b_id529))) \<longrightarrow> (q_id527 <= a_id528))))) & (\<exists> k_id530::int. ((1 <= k_id530) & (x = (q_id527 * k_id530))))) \<longrightarrow> (In q_id527 ps)))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)
  ** (&(''n'') # INT |-> n)
  ** (&(''p'') # INT |-> p)) |-- (  \<lceil>((p + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (p + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (p::int).
      (((Znth p counts 0) ~= 0) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= (n + 1)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id537::int. (((((2 <= q_id537) & (q_id537 < p)) & (\<forall> a_id538::int. (\<forall> b_id539::int. (((2 <= a_id538) & (q_id537 = (a_id538 * b_id539))) \<longrightarrow> (q_id537 <= a_id538))))) & (\<exists> k_id540::int. ((1 <= k_id540) & (x = (q_id537 * k_id540))))) \<longrightarrow> (In q_id537 ps)))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)
  ** (&(''n'') # INT |-> n)
  ** (&(''p'') # INT |-> p)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (n::int) (counts::(int list)).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  (&(''cnt'') # INT |->_)
  ** (&(''n'') # INT |-> n)
  ** (IntArray.full &(''ndiv'') (3005::int) counts)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (n::int) (counts::(int list)).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  (&(''v'') # INT |->_)
  ** (&(''cnt'') # INT |-> 0)
  ** (&(''n'') # INT |-> n)
  ** (IntArray.full &(''ndiv'') (3005::int) counts)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      ((v <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)
  ** (&(''n'') # INT |-> n)
  ** (&(''v'') # INT |-> v)
  ** (&(''cnt'') # INT |-> cnt)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      (((Znth v counts 0) = 2) \<longrightarrow>
      (v <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)
  ** (&(''n'') # INT |-> n)
  ** (&(''v'') # INT |-> v)
  ** (&(''cnt'') # INT |-> cnt)) |-- (  \<lceil>((cnt + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (cnt + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      (((Znth v counts 0) = 2) \<longrightarrow>
      (v <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)
  ** (&(''n'') # INT |-> n)
  ** (&(''v'') # INT |-> v)
  ** (&(''cnt'') # INT |-> cnt)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_15 :: "bool" where
  "solver_safety_wit_15 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      (((Znth v counts 0) = 2) \<longrightarrow>
      (v <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)
  ** (&(''n'') # INT |-> n)
  ** (&(''v'') # INT |-> v)
  ** (&(''cnt'') # INT |-> (cnt + 1))) |-- (  \<lceil>((v + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (v + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16 :: "bool" where
  "solver_safety_wit_16 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      (((Znth v counts 0) = 2) \<longrightarrow>
      (v <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)
  ** (&(''n'') # INT |-> n)
  ** (&(''v'') # INT |-> v)
  ** (&(''cnt'') # INT |-> (cnt + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_17 :: "bool" where
  "solver_safety_wit_17 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      (((Znth v counts 0) ~= 2) \<longrightarrow>
      (v <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)
  ** (&(''n'') # INT |-> n)
  ** (&(''v'') # INT |-> v)
  ** (&(''cnt'') # INT |-> cnt)) |-- (  \<lceil>((v + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (v + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_18 :: "bool" where
  "solver_safety_wit_18 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      (((Znth v counts 0) ~= 2) \<longrightarrow>
      (v <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)
  ** (&(''n'') # INT |-> n)
  ** (&(''v'') # INT |-> v)
  ** (&(''cnt'') # INT |-> cnt)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) (repeat_Z (0::int) (3005::int) :: (int list)))) |-- (  EX counts::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>((2::int) <= 2)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (2 - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < 2)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id556::int. (((((2 <= q_id556) & (q_id556 < 2)) & (\<forall> a_id557::int. (\<forall> b_id558::int. (((2 <= a_id557) & (q_id556 = (a_id557 * b_id558))) \<longrightarrow> (q_id556 <= a_id557))))) & (\<exists> k_id559::int. ((1 <= k_id559) & (x = (q_id556 * k_id559))))) \<longrightarrow> (In q_id556 ps))))))))\<rceil>\<^sub>p
  &&  (IntArray.full &(''ndiv'') (3005::int) counts)))))) \<or>
(
(\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> x_id560::int. (((1 <= x_id560) & (x_id560 <= n)) \<longrightarrow> (((0 <= (Znth x_id560 (repeat_Z (0::int) (3005::int) :: (int list)) 0)) & ((Znth x_id560 (repeat_Z (0::int) (3005::int) :: (int list)) 0) <= (2 - 2))) & (\<exists> ps_id561::(int list). (((((Zlength ps_id561) = (Znth x_id560 (repeat_Z (0::int) (3005::int) :: (int list)) 0)) & (NoDup ps_id561)) & (\<forall> q_id562::int. ((In q_id562 ps_id561) \<longrightarrow> ((((2 <= q_id562) & (q_id562 < 2)) & (\<forall> a_id563::int. (\<forall> b_id564::int. (((2 <= a_id563) & (q_id562 = (a_id563 * b_id564))) \<longrightarrow> (q_id562 <= a_id563))))) & (\<exists> k_id565::int. ((1 <= k_id565) & (x_id560 = (q_id562 * k_id565)))))))) & (\<forall> q_id566::int. (((((2 <= q_id566) & (q_id566 < 2)) & (\<forall> a_id567::int. (\<forall> b_id568::int. (((2 <= a_id567) & (q_id566 = (a_id567 * b_id568))) \<longrightarrow> (q_id566 <= a_id567))))) & (\<exists> k_id569::int. ((1 <= k_id569) & (x_id560 = (q_id566 * k_id569))))) \<longrightarrow> (In q_id566 ps_id561))))))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (repeat_Z (0::int) (3005::int) :: (int list))) = 3005)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x (repeat_Z (0::int) (3005::int) :: (int list)) 0)) & ((Znth x (repeat_Z (0::int) (3005::int) :: (int list)) 0) <= (2 - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x (repeat_Z (0::int) (3005::int) :: (int list)) 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < 2)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id576::int. (((((2 <= q_id576) & (q_id576 < 2)) & (\<forall> a_id577::int. (\<forall> b_id578::int. (((2 <= a_id577) & (q_id576 = (a_id577 * b_id578))) \<longrightarrow> (q_id576 <= a_id577))))) & (\<exists> k_id579::int. ((1 <= k_id579) & (x = (q_id576 * k_id579))))) \<longrightarrow> (In q_id576 ps))))))))))"

abbreviation solver_entail_wit_1_split_goal_2 :: "bool" where
  "solver_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((Zlength (repeat_Z (0::int) (3005::int) :: (int list))) = 3005)))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (n::int) (counts::(int list)) (p::int).
      (((Znth p counts 0) = 0) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= (n + 1)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id586::int. (((((2 <= q_id586) & (q_id586 < p)) & (\<forall> a_id587::int. (\<forall> b_id588::int. (((2 <= a_id587) & (q_id586 = (a_id587 * b_id588))) \<longrightarrow> (q_id586 <= a_id587))))) & (\<exists> k_id589::int. ((1 <= k_id589) & (x = (q_id586 * k_id589))))) \<longrightarrow> (In q_id586 ps)))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)) |-- (  EX counts_2::(int list). EX t::int.
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> a_id590::int. (\<forall> b_id591::int. (((2 <= a_id590) & (p = (a_id590 * b_id591))) \<longrightarrow> (p <= a_id590))))\<rceil>\<^sub>p &&
  \<lceil>(p <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= (n + p))\<rceil>\<^sub>p &&
  \<lceil>(1 <= t)\<rceil>\<^sub>p &&
  \<lceil>(p = (p * t))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id592::int. (((1 <= x_id592) & (x_id592 <= n)) \<longrightarrow> (((0 <= (Znth x_id592 counts_2 0)) & ((Znth x_id592 counts_2 0) <= (p - 1))) & (\<exists> ps_id593::(int list). (((((Zlength ps_id593) = (Znth x_id592 counts_2 0)) & (NoDup ps_id593)) & (\<forall> q_id594::int. ((In q_id594 ps_id593) \<longrightarrow> ((((2 <= q_id594) & (\<forall> a_id595::int. (\<forall> b_id596::int. (((2 <= a_id595) & (q_id594 = (a_id595 * b_id596))) \<longrightarrow> (q_id594 <= a_id595))))) & (\<exists> k_id597::int. ((1 <= k_id597) & (x_id592 = (q_id594 * k_id597))))) & ((q_id594 < p) | ((q_id594 = p) & (x_id592 < p))))))) & (\<forall> q_id598::int. (((((2 <= q_id598) & (\<forall> a_id599::int. (\<forall> b_id600::int. (((2 <= a_id599) & (q_id598 = (a_id599 * b_id600))) \<longrightarrow> (q_id598 <= a_id599))))) & (\<exists> k_id601::int. ((1 <= k_id601) & (x_id592 = (q_id598 * k_id601))))) & ((q_id598 < p) | ((q_id598 = p) & (x_id592 < p)))) \<longrightarrow> (In q_id598 ps_id593))))))))\<rceil>\<^sub>p
  &&  (IntArray.full &(''ndiv'') (3005::int) counts_2)))))) \<or>
(
(\<forall> (n::int) (counts::(int list)) (p::int).
      (((Znth p counts 0) = 0) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= (n + 1)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x_id602::int. (((1 <= x_id602) & (x_id602 <= n)) \<longrightarrow> (((0 <= (Znth x_id602 counts 0)) & ((Znth x_id602 counts 0) <= (p - 2))) & (\<exists> ps_id603::(int list). (((((Zlength ps_id603) = (Znth x_id602 counts 0)) & (NoDup ps_id603)) & (\<forall> q_id604::int. ((In q_id604 ps_id603) \<longrightarrow> ((((2 <= q_id604) & (q_id604 < p)) & (\<forall> a_id605::int. (\<forall> b_id606::int. (((2 <= a_id605) & (q_id604 = (a_id605 * b_id606))) \<longrightarrow> (q_id604 <= a_id605))))) & (\<exists> k_id607::int. ((1 <= k_id607) & (x_id602 = (q_id604 * k_id607)))))))) & (\<forall> q_id608::int. (((((2 <= q_id608) & (q_id608 < p)) & (\<forall> a_id609::int. (\<forall> b_id610::int. (((2 <= a_id609) & (q_id608 = (a_id609 * b_id610))) \<longrightarrow> (q_id608 <= a_id609))))) & (\<exists> k_id611::int. ((1 <= k_id611) & (x_id602 = (q_id608 * k_id611))))) \<longrightarrow> (In q_id608 ps_id603)))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX t::int.
  \<lceil>(\<forall> a_id612::int. (\<forall> b_id613::int. (((2 <= a_id612) & (p = (a_id612 * b_id613))) \<longrightarrow> (p <= a_id612))))\<rceil>\<^sub>p &&
  \<lceil>(p <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= (n + p))\<rceil>\<^sub>p &&
  \<lceil>(1 <= t)\<rceil>\<^sub>p &&
  \<lceil>(p = (p * t))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id614::int. (((1 <= x_id614) & (x_id614 <= n)) \<longrightarrow> (((0 <= (Znth x_id614 counts 0)) & ((Znth x_id614 counts 0) <= (p - 1))) & (\<exists> ps_id615::(int list). (((((Zlength ps_id615) = (Znth x_id614 counts 0)) & (NoDup ps_id615)) & (\<forall> q_id616::int. ((In q_id616 ps_id615) \<longrightarrow> ((((2 <= q_id616) & (\<forall> a_id617::int. (\<forall> b_id618::int. (((2 <= a_id617) & (q_id616 = (a_id617 * b_id618))) \<longrightarrow> (q_id616 <= a_id617))))) & (\<exists> k_id619::int. ((1 <= k_id619) & (x_id614 = (q_id616 * k_id619))))) & ((q_id616 < p) | ((q_id616 = p) & (x_id614 < p))))))) & (\<forall> q_id620::int. (((((2 <= q_id620) & (\<forall> a_id621::int. (\<forall> b_id622::int. (((2 <= a_id621) & (q_id620 = (a_id621 * b_id622))) \<longrightarrow> (q_id620 <= a_id621))))) & (\<exists> k_id623::int. ((1 <= k_id623) & (x_id614 = (q_id620 * k_id623))))) & ((q_id620 < p) | ((q_id620 = p) & (x_id614 < p)))) \<longrightarrow> (In q_id620 ps_id615))))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_3 :: "bool" where
  "solver_entail_wit_3 \<equiv>
    (
(\<forall> (n::int) (counts::(int list)) (t::int) (p::int) (m::int).
      ((m <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (p = (a * b))) \<longrightarrow> (p <= a)))) \<longrightarrow>
      (p <= m) \<longrightarrow>
      (m <= (n + p)) \<longrightarrow>
      (1 <= t) \<longrightarrow>
      (m = (p * t)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id629::int. (\<forall> b_id630::int. (((2 <= a_id629) & (q = (a_id629 * b_id630))) \<longrightarrow> (q <= a_id629))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id632::int. (((((2 <= q_id632) & (\<forall> a_id633::int. (\<forall> b_id634::int. (((2 <= a_id633) & (q_id632 = (a_id633 * b_id634))) \<longrightarrow> (q_id632 <= a_id633))))) & (\<exists> k_id635::int. ((1 <= k_id635) & (x = (q_id632 * k_id635))))) & ((q_id632 < p) | ((q_id632 = p) & (x < m)))) \<longrightarrow> (In q_id632 ps)))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) (replace_Znth m ((Znth m counts 0) + 1) counts :: (int list)))) |-- (  EX counts_2::(int list). EX t_2::int.
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> a_id636::int. (\<forall> b_id637::int. (((2 <= a_id636) & (p = (a_id636 * b_id637))) \<longrightarrow> (p <= a_id636))))\<rceil>\<^sub>p &&
  \<lceil>(p <= (m + p))\<rceil>\<^sub>p &&
  \<lceil>((m + p) <= (n + p))\<rceil>\<^sub>p &&
  \<lceil>(1 <= t_2)\<rceil>\<^sub>p &&
  \<lceil>((m + p) = (p * t_2))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id638::int. (((1 <= x_id638) & (x_id638 <= n)) \<longrightarrow> (((0 <= (Znth x_id638 counts_2 0)) & ((Znth x_id638 counts_2 0) <= (p - 1))) & (\<exists> ps_id639::(int list). (((((Zlength ps_id639) = (Znth x_id638 counts_2 0)) & (NoDup ps_id639)) & (\<forall> q_id640::int. ((In q_id640 ps_id639) \<longrightarrow> ((((2 <= q_id640) & (\<forall> a_id641::int. (\<forall> b_id642::int. (((2 <= a_id641) & (q_id640 = (a_id641 * b_id642))) \<longrightarrow> (q_id640 <= a_id641))))) & (\<exists> k_id643::int. ((1 <= k_id643) & (x_id638 = (q_id640 * k_id643))))) & ((q_id640 < p) | ((q_id640 = p) & (x_id638 < (m + p)))))))) & (\<forall> q_id644::int. (((((2 <= q_id644) & (\<forall> a_id645::int. (\<forall> b_id646::int. (((2 <= a_id645) & (q_id644 = (a_id645 * b_id646))) \<longrightarrow> (q_id644 <= a_id645))))) & (\<exists> k_id647::int. ((1 <= k_id647) & (x_id638 = (q_id644 * k_id647))))) & ((q_id644 < p) | ((q_id644 = p) & (x_id638 < (m + p))))) \<longrightarrow> (In q_id644 ps_id639))))))))\<rceil>\<^sub>p
  &&  (IntArray.full &(''ndiv'') (3005::int) counts_2)))))) \<or>
(
(\<forall> (n::int) (counts::(int list)) (t::int) (p::int) (m::int).
      ((m <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (\<forall> a_id648::int. (\<forall> b_id649::int. (((2 <= a_id648) & (p = (a_id648 * b_id649))) \<longrightarrow> (p <= a_id648)))) \<longrightarrow>
      (p <= m) \<longrightarrow>
      (m <= (n + p)) \<longrightarrow>
      (1 <= t) \<longrightarrow>
      (m = (p * t)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x_id650::int. (((1 <= x_id650) & (x_id650 <= n)) \<longrightarrow> (((0 <= (Znth x_id650 counts 0)) & ((Znth x_id650 counts 0) <= (p - 1))) & (\<exists> ps_id651::(int list). (((((Zlength ps_id651) = (Znth x_id650 counts 0)) & (NoDup ps_id651)) & (\<forall> q_id652::int. ((In q_id652 ps_id651) \<longrightarrow> ((((2 <= q_id652) & (\<forall> a_id653::int. (\<forall> b_id654::int. (((2 <= a_id653) & (q_id652 = (a_id653 * b_id654))) \<longrightarrow> (q_id652 <= a_id653))))) & (\<exists> k_id655::int. ((1 <= k_id655) & (x_id650 = (q_id652 * k_id655))))) & ((q_id652 < p) | ((q_id652 = p) & (x_id650 < m))))))) & (\<forall> q_id656::int. (((((2 <= q_id656) & (\<forall> a_id657::int. (\<forall> b_id658::int. (((2 <= a_id657) & (q_id656 = (a_id657 * b_id658))) \<longrightarrow> (q_id656 <= a_id657))))) & (\<exists> k_id659::int. ((1 <= k_id659) & (x_id650 = (q_id656 * k_id659))))) & ((q_id656 < p) | ((q_id656 = p) & (x_id650 < m)))) \<longrightarrow> (In q_id656 ps_id651)))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX t_2::int.
  \<lceil>(p <= ((p * t) + p))\<rceil>\<^sub>p &&
  \<lceil>(((p * t) + p) <= (n + p))\<rceil>\<^sub>p &&
  \<lceil>(1 <= t_2)\<rceil>\<^sub>p &&
  \<lceil>(((p * t) + p) = (p * t_2))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (replace_Znth (p * t) ((Znth (p * t) counts 0) + 1) counts :: (int list))) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id660::int. (((1 <= x_id660) & (x_id660 <= n)) \<longrightarrow> (((0 <= (Znth x_id660 (replace_Znth (p * t) ((Znth (p * t) counts 0) + 1) counts :: (int list)) 0)) & ((Znth x_id660 (replace_Znth (p * t) ((Znth (p * t) counts 0) + 1) counts :: (int list)) 0) <= (p - 1))) & (\<exists> ps_id661::(int list). (((((Zlength ps_id661) = (Znth x_id660 (replace_Znth (p * t) ((Znth (p * t) counts 0) + 1) counts :: (int list)) 0)) & (NoDup ps_id661)) & (\<forall> q_id662::int. ((In q_id662 ps_id661) \<longrightarrow> ((((2 <= q_id662) & (\<forall> a_id663::int. (\<forall> b_id664::int. (((2 <= a_id663) & (q_id662 = (a_id663 * b_id664))) \<longrightarrow> (q_id662 <= a_id663))))) & (\<exists> k_id665::int. ((1 <= k_id665) & (x_id660 = (q_id662 * k_id665))))) & ((q_id662 < p) | ((q_id662 = p) & (x_id660 < ((p * t) + p)))))))) & (\<forall> q_id666::int. (((((2 <= q_id666) & (\<forall> a_id667::int. (\<forall> b_id668::int. (((2 <= a_id667) & (q_id666 = (a_id667 * b_id668))) \<longrightarrow> (q_id666 <= a_id667))))) & (\<exists> k_id669::int. ((1 <= k_id669) & (x_id660 = (q_id666 * k_id669))))) & ((q_id666 < p) | ((q_id666 = p) & (x_id660 < ((p * t) + p))))) \<longrightarrow> (In q_id666 ps_id661))))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4 :: "bool" where
  "solver_entail_wit_4 \<equiv>
    (
(\<forall> (n::int) (counts::(int list)) (p::int).
      ((p > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= (n + 1)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id676::int. (((((2 <= q_id676) & (q_id676 < p)) & (\<forall> a_id677::int. (\<forall> b_id678::int. (((2 <= a_id677) & (q_id676 = (a_id677 * b_id678))) \<longrightarrow> (q_id676 <= a_id677))))) & (\<exists> k_id679::int. ((1 <= k_id679) & (x = (q_id676 * k_id679))))) \<longrightarrow> (In q_id676 ps)))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)) |-- (  EX counts_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id680::int. (((1 <= x_id680) & (x_id680 <= n)) \<longrightarrow> (((0 <= (Znth x_id680 counts_2 0)) & ((Znth x_id680 counts_2 0) <= (n - 1))) & ((((Znth x_id680 counts_2 0) = 2) & (AlmostPrime x_id680)) | (((Znth x_id680 counts_2 0) ~= 2) & ~((AlmostPrime x_id680)))))))\<rceil>\<^sub>p
  &&  (IntArray.full &(''ndiv'') (3005::int) counts_2)))))) \<or>
(
(\<forall> (n::int) (counts::(int list)) (p::int).
      ((p > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= (n + 1)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x_id681::int. (((1 <= x_id681) & (x_id681 <= n)) \<longrightarrow> (((0 <= (Znth x_id681 counts 0)) & ((Znth x_id681 counts 0) <= (p - 2))) & (\<exists> ps_id682::(int list). (((((Zlength ps_id682) = (Znth x_id681 counts 0)) & (NoDup ps_id682)) & (\<forall> q_id683::int. ((In q_id683 ps_id682) \<longrightarrow> ((((2 <= q_id683) & (q_id683 < p)) & (\<forall> a_id684::int. (\<forall> b_id685::int. (((2 <= a_id684) & (q_id683 = (a_id684 * b_id685))) \<longrightarrow> (q_id683 <= a_id684))))) & (\<exists> k_id686::int. ((1 <= k_id686) & (x_id681 = (q_id683 * k_id686)))))))) & (\<forall> q_id687::int. (((((2 <= q_id687) & (q_id687 < p)) & (\<forall> a_id688::int. (\<forall> b_id689::int. (((2 <= a_id688) & (q_id687 = (a_id688 * b_id689))) \<longrightarrow> (q_id687 <= a_id688))))) & (\<exists> k_id690::int. ((1 <= k_id690) & (x_id681 = (q_id687 * k_id690))))) \<longrightarrow> (In q_id687 ps_id682)))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> x_id691::int. (((1 <= x_id691) & (x_id691 <= n)) \<longrightarrow> (((0 <= (Znth x_id691 counts 0)) & ((Znth x_id691 counts 0) <= (n - 1))) & ((((Znth x_id691 counts 0) = 2) & (AlmostPrime x_id691)) | (((Znth x_id691 counts 0) ~= 2) & ~((AlmostPrime x_id691)))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_split_goal_1 :: "bool" where
  "solver_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (p::int).
      ((p > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= (n + 1)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id698::int. (((((2 <= q_id698) & (q_id698 < p)) & (\<forall> a_id699::int. (\<forall> b_id700::int. (((2 <= a_id699) & (q_id698 = (a_id699 * b_id700))) \<longrightarrow> (q_id698 <= a_id699))))) & (\<exists> k_id701::int. ((1 <= k_id701) & (x = (q_id698 * k_id701))))) \<longrightarrow> (In q_id698 ps)))))))) \<longrightarrow>
      (\<forall> x_id702::int. (((1 <= x_id702) & (x_id702 <= n)) \<longrightarrow> (((0 <= (Znth x_id702 counts 0)) & ((Znth x_id702 counts 0) <= (n - 1))) & ((((Znth x_id702 counts 0) = 2) & (AlmostPrime x_id702)) | (((Znth x_id702 counts 0) ~= 2) & ~((AlmostPrime x_id702)))))))))"

abbreviation solver_entail_wit_5_1 :: "bool" where
  "solver_entail_wit_5_1 \<equiv>
    (
(\<forall> (n::int) (counts::(int list)) (t::int) (p::int) (m::int).
      ((m > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (p = (a * b))) \<longrightarrow> (p <= a)))) \<longrightarrow>
      (p <= m) \<longrightarrow>
      (m <= (n + p)) \<longrightarrow>
      (1 <= t) \<longrightarrow>
      (m = (p * t)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id708::int. (\<forall> b_id709::int. (((2 <= a_id708) & (q = (a_id708 * b_id709))) \<longrightarrow> (q <= a_id708))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id711::int. (((((2 <= q_id711) & (\<forall> a_id712::int. (\<forall> b_id713::int. (((2 <= a_id712) & (q_id711 = (a_id712 * b_id713))) \<longrightarrow> (q_id711 <= a_id712))))) & (\<exists> k_id714::int. ((1 <= k_id714) & (x = (q_id711 * k_id714))))) & ((q_id711 < p) | ((q_id711 = p) & (x < m)))) \<longrightarrow> (In q_id711 ps)))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)) |-- (  EX counts_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (p + 1))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id715::int. (((1 <= x_id715) & (x_id715 <= n)) \<longrightarrow> (((0 <= (Znth x_id715 counts_2 0)) & ((Znth x_id715 counts_2 0) <= ((p + 1) - 2))) & (\<exists> ps_id716::(int list). (((((Zlength ps_id716) = (Znth x_id715 counts_2 0)) & (NoDup ps_id716)) & (\<forall> q_id717::int. ((In q_id717 ps_id716) \<longrightarrow> ((((2 <= q_id717) & (q_id717 < (p + 1))) & (\<forall> a_id718::int. (\<forall> b_id719::int. (((2 <= a_id718) & (q_id717 = (a_id718 * b_id719))) \<longrightarrow> (q_id717 <= a_id718))))) & (\<exists> k_id720::int. ((1 <= k_id720) & (x_id715 = (q_id717 * k_id720)))))))) & (\<forall> q_id721::int. (((((2 <= q_id721) & (q_id721 < (p + 1))) & (\<forall> a_id722::int. (\<forall> b_id723::int. (((2 <= a_id722) & (q_id721 = (a_id722 * b_id723))) \<longrightarrow> (q_id721 <= a_id722))))) & (\<exists> k_id724::int. ((1 <= k_id724) & (x_id715 = (q_id721 * k_id724))))) \<longrightarrow> (In q_id721 ps_id716))))))))\<rceil>\<^sub>p
  &&  (IntArray.full &(''ndiv'') (3005::int) counts_2)))))) \<or>
(
(\<forall> (n::int) (counts::(int list)) (t::int) (p::int) (m::int).
      ((m > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (\<forall> a_id725::int. (\<forall> b_id726::int. (((2 <= a_id725) & (p = (a_id725 * b_id726))) \<longrightarrow> (p <= a_id725)))) \<longrightarrow>
      (p <= m) \<longrightarrow>
      (m <= (n + p)) \<longrightarrow>
      (1 <= t) \<longrightarrow>
      (m = (p * t)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x_id727::int. (((1 <= x_id727) & (x_id727 <= n)) \<longrightarrow> (((0 <= (Znth x_id727 counts 0)) & ((Znth x_id727 counts 0) <= (p - 1))) & (\<exists> ps_id728::(int list). (((((Zlength ps_id728) = (Znth x_id727 counts 0)) & (NoDup ps_id728)) & (\<forall> q_id729::int. ((In q_id729 ps_id728) \<longrightarrow> ((((2 <= q_id729) & (\<forall> a_id730::int. (\<forall> b_id731::int. (((2 <= a_id730) & (q_id729 = (a_id730 * b_id731))) \<longrightarrow> (q_id729 <= a_id730))))) & (\<exists> k_id732::int. ((1 <= k_id732) & (x_id727 = (q_id729 * k_id732))))) & ((q_id729 < p) | ((q_id729 = p) & (x_id727 < m))))))) & (\<forall> q_id733::int. (((((2 <= q_id733) & (\<forall> a_id734::int. (\<forall> b_id735::int. (((2 <= a_id734) & (q_id733 = (a_id734 * b_id735))) \<longrightarrow> (q_id733 <= a_id734))))) & (\<exists> k_id736::int. ((1 <= k_id736) & (x_id727 = (q_id733 * k_id736))))) & ((q_id733 < p) | ((q_id733 = p) & (x_id727 < m)))) \<longrightarrow> (In q_id733 ps_id728)))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> x_id737::int. (((1 <= x_id737) & (x_id737 <= n)) \<longrightarrow> (((0 <= (Znth x_id737 counts 0)) & ((Znth x_id737 counts 0) <= ((p + 1) - 2))) & (\<exists> ps_id738::(int list). (((((Zlength ps_id738) = (Znth x_id737 counts 0)) & (NoDup ps_id738)) & (\<forall> q_id739::int. ((In q_id739 ps_id738) \<longrightarrow> ((((2 <= q_id739) & (q_id739 < (p + 1))) & (\<forall> a_id740::int. (\<forall> b_id741::int. (((2 <= a_id740) & (q_id739 = (a_id740 * b_id741))) \<longrightarrow> (q_id739 <= a_id740))))) & (\<exists> k_id742::int. ((1 <= k_id742) & (x_id737 = (q_id739 * k_id742)))))))) & (\<forall> q_id743::int. (((((2 <= q_id743) & (q_id743 < (p + 1))) & (\<forall> a_id744::int. (\<forall> b_id745::int. (((2 <= a_id744) & (q_id743 = (a_id744 * b_id745))) \<longrightarrow> (q_id743 <= a_id744))))) & (\<exists> k_id746::int. ((1 <= k_id746) & (x_id737 = (q_id743 * k_id746))))) \<longrightarrow> (In q_id743 ps_id738))))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_5_1_split_goal_1 :: "bool" where
  "solver_entail_wit_5_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (t::int) (p::int) (m::int).
      ((m > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (p = (a * b))) \<longrightarrow> (p <= a)))) \<longrightarrow>
      (p <= m) \<longrightarrow>
      (m <= (n + p)) \<longrightarrow>
      (1 <= t) \<longrightarrow>
      (m = (p * t)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id752::int. (\<forall> b_id753::int. (((2 <= a_id752) & (q = (a_id752 * b_id753))) \<longrightarrow> (q <= a_id752))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id755::int. (((((2 <= q_id755) & (\<forall> a_id756::int. (\<forall> b_id757::int. (((2 <= a_id756) & (q_id755 = (a_id756 * b_id757))) \<longrightarrow> (q_id755 <= a_id756))))) & (\<exists> k_id758::int. ((1 <= k_id758) & (x = (q_id755 * k_id758))))) & ((q_id755 < p) | ((q_id755 = p) & (x < m)))) \<longrightarrow> (In q_id755 ps)))))))) \<longrightarrow>
      (\<forall> x_id759::int. (((1 <= x_id759) & (x_id759 <= n)) \<longrightarrow> (((0 <= (Znth x_id759 counts 0)) & ((Znth x_id759 counts 0) <= ((p + 1) - 2))) & (\<exists> ps_id760::(int list). (((((Zlength ps_id760) = (Znth x_id759 counts 0)) & (NoDup ps_id760)) & (\<forall> q_id761::int. ((In q_id761 ps_id760) \<longrightarrow> ((((2 <= q_id761) & (q_id761 < (p + 1))) & (\<forall> a_id762::int. (\<forall> b_id763::int. (((2 <= a_id762) & (q_id761 = (a_id762 * b_id763))) \<longrightarrow> (q_id761 <= a_id762))))) & (\<exists> k_id764::int. ((1 <= k_id764) & (x_id759 = (q_id761 * k_id764)))))))) & (\<forall> q_id765::int. (((((2 <= q_id765) & (q_id765 < (p + 1))) & (\<forall> a_id766::int. (\<forall> b_id767::int. (((2 <= a_id766) & (q_id765 = (a_id766 * b_id767))) \<longrightarrow> (q_id765 <= a_id766))))) & (\<exists> k_id768::int. ((1 <= k_id768) & (x_id759 = (q_id765 * k_id768))))) \<longrightarrow> (In q_id765 ps_id760))))))))))"

abbreviation solver_entail_wit_5_2 :: "bool" where
  "solver_entail_wit_5_2 \<equiv>
    (
(\<forall> (n::int) (counts::(int list)) (p::int).
      (((Znth p counts 0) ~= 0) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= (n + 1)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id775::int. (((((2 <= q_id775) & (q_id775 < p)) & (\<forall> a_id776::int. (\<forall> b_id777::int. (((2 <= a_id776) & (q_id775 = (a_id776 * b_id777))) \<longrightarrow> (q_id775 <= a_id776))))) & (\<exists> k_id778::int. ((1 <= k_id778) & (x = (q_id775 * k_id778))))) \<longrightarrow> (In q_id775 ps)))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)) |-- (  EX counts_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (p + 1))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id779::int. (((1 <= x_id779) & (x_id779 <= n)) \<longrightarrow> (((0 <= (Znth x_id779 counts_2 0)) & ((Znth x_id779 counts_2 0) <= ((p + 1) - 2))) & (\<exists> ps_id780::(int list). (((((Zlength ps_id780) = (Znth x_id779 counts_2 0)) & (NoDup ps_id780)) & (\<forall> q_id781::int. ((In q_id781 ps_id780) \<longrightarrow> ((((2 <= q_id781) & (q_id781 < (p + 1))) & (\<forall> a_id782::int. (\<forall> b_id783::int. (((2 <= a_id782) & (q_id781 = (a_id782 * b_id783))) \<longrightarrow> (q_id781 <= a_id782))))) & (\<exists> k_id784::int. ((1 <= k_id784) & (x_id779 = (q_id781 * k_id784)))))))) & (\<forall> q_id785::int. (((((2 <= q_id785) & (q_id785 < (p + 1))) & (\<forall> a_id786::int. (\<forall> b_id787::int. (((2 <= a_id786) & (q_id785 = (a_id786 * b_id787))) \<longrightarrow> (q_id785 <= a_id786))))) & (\<exists> k_id788::int. ((1 <= k_id788) & (x_id779 = (q_id785 * k_id788))))) \<longrightarrow> (In q_id785 ps_id780))))))))\<rceil>\<^sub>p
  &&  (IntArray.full &(''ndiv'') (3005::int) counts_2)))))) \<or>
(
(\<forall> (n::int) (counts::(int list)) (p::int).
      (((Znth p counts 0) ~= 0) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= (n + 1)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x_id789::int. (((1 <= x_id789) & (x_id789 <= n)) \<longrightarrow> (((0 <= (Znth x_id789 counts 0)) & ((Znth x_id789 counts 0) <= (p - 2))) & (\<exists> ps_id790::(int list). (((((Zlength ps_id790) = (Znth x_id789 counts 0)) & (NoDup ps_id790)) & (\<forall> q_id791::int. ((In q_id791 ps_id790) \<longrightarrow> ((((2 <= q_id791) & (q_id791 < p)) & (\<forall> a_id792::int. (\<forall> b_id793::int. (((2 <= a_id792) & (q_id791 = (a_id792 * b_id793))) \<longrightarrow> (q_id791 <= a_id792))))) & (\<exists> k_id794::int. ((1 <= k_id794) & (x_id789 = (q_id791 * k_id794)))))))) & (\<forall> q_id795::int. (((((2 <= q_id795) & (q_id795 < p)) & (\<forall> a_id796::int. (\<forall> b_id797::int. (((2 <= a_id796) & (q_id795 = (a_id796 * b_id797))) \<longrightarrow> (q_id795 <= a_id796))))) & (\<exists> k_id798::int. ((1 <= k_id798) & (x_id789 = (q_id795 * k_id798))))) \<longrightarrow> (In q_id795 ps_id790)))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> x_id799::int. (((1 <= x_id799) & (x_id799 <= n)) \<longrightarrow> (((0 <= (Znth x_id799 counts 0)) & ((Znth x_id799 counts 0) <= ((p + 1) - 2))) & (\<exists> ps_id800::(int list). (((((Zlength ps_id800) = (Znth x_id799 counts 0)) & (NoDup ps_id800)) & (\<forall> q_id801::int. ((In q_id801 ps_id800) \<longrightarrow> ((((2 <= q_id801) & (q_id801 < (p + 1))) & (\<forall> a_id802::int. (\<forall> b_id803::int. (((2 <= a_id802) & (q_id801 = (a_id802 * b_id803))) \<longrightarrow> (q_id801 <= a_id802))))) & (\<exists> k_id804::int. ((1 <= k_id804) & (x_id799 = (q_id801 * k_id804)))))))) & (\<forall> q_id805::int. (((((2 <= q_id805) & (q_id805 < (p + 1))) & (\<forall> a_id806::int. (\<forall> b_id807::int. (((2 <= a_id806) & (q_id805 = (a_id806 * b_id807))) \<longrightarrow> (q_id805 <= a_id806))))) & (\<exists> k_id808::int. ((1 <= k_id808) & (x_id799 = (q_id805 * k_id808))))) \<longrightarrow> (In q_id805 ps_id800))))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_5_2_split_goal_1 :: "bool" where
  "solver_entail_wit_5_2_split_goal_1 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (p::int).
      (((Znth p counts 0) ~= 0) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= (n + 1)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id815::int. (((((2 <= q_id815) & (q_id815 < p)) & (\<forall> a_id816::int. (\<forall> b_id817::int. (((2 <= a_id816) & (q_id815 = (a_id816 * b_id817))) \<longrightarrow> (q_id815 <= a_id816))))) & (\<exists> k_id818::int. ((1 <= k_id818) & (x = (q_id815 * k_id818))))) \<longrightarrow> (In q_id815 ps)))))))) \<longrightarrow>
      (\<forall> x_id819::int. (((1 <= x_id819) & (x_id819 <= n)) \<longrightarrow> (((0 <= (Znth x_id819 counts 0)) & ((Znth x_id819 counts 0) <= ((p + 1) - 2))) & (\<exists> ps_id820::(int list). (((((Zlength ps_id820) = (Znth x_id819 counts 0)) & (NoDup ps_id820)) & (\<forall> q_id821::int. ((In q_id821 ps_id820) \<longrightarrow> ((((2 <= q_id821) & (q_id821 < (p + 1))) & (\<forall> a_id822::int. (\<forall> b_id823::int. (((2 <= a_id822) & (q_id821 = (a_id822 * b_id823))) \<longrightarrow> (q_id821 <= a_id822))))) & (\<exists> k_id824::int. ((1 <= k_id824) & (x_id819 = (q_id821 * k_id824)))))))) & (\<forall> q_id825::int. (((((2 <= q_id825) & (q_id825 < (p + 1))) & (\<forall> a_id826::int. (\<forall> b_id827::int. (((2 <= a_id826) & (q_id825 = (a_id826 * b_id827))) \<longrightarrow> (q_id825 <= a_id826))))) & (\<exists> k_id828::int. ((1 <= k_id828) & (x_id819 = (q_id825 * k_id828))))) \<longrightarrow> (In q_id825 ps_id820))))))))))"

abbreviation solver_entail_wit_6 :: "bool" where
  "solver_entail_wit_6 \<equiv>
    (
(\<forall> (n::int) (counts::(int list)).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)) |-- (  EX counts_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= (1 - 1))\<rceil>\<^sub>p &&
  \<lceil>(Spec ((1::int) - 1) (0::int))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id830::int. (((1 <= x_id830) & (x_id830 <= n)) \<longrightarrow> (((0 <= (Znth x_id830 counts_2 0)) & ((Znth x_id830 counts_2 0) <= (n - 1))) & ((((Znth x_id830 counts_2 0) = 2) & (AlmostPrime x_id830)) | (((Znth x_id830 counts_2 0) ~= 2) & ~((AlmostPrime x_id830)))))))\<rceil>\<^sub>p
  &&  (IntArray.full &(''ndiv'') (3005::int) counts_2)))))) \<or>
(
(\<forall> (n::int) (counts::(int list)).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x_id831::int. (((1 <= x_id831) & (x_id831 <= n)) \<longrightarrow> (((0 <= (Znth x_id831 counts 0)) & ((Znth x_id831 counts 0) <= (n - 1))) & ((((Znth x_id831 counts 0) = 2) & (AlmostPrime x_id831)) | (((Znth x_id831 counts 0) ~= 2) & ~((AlmostPrime x_id831))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec ((1::int) - 1) (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_6_split_goal_1 :: "bool" where
  "solver_entail_wit_6_split_goal_1 \<equiv>
    (\<forall> (n::int) (counts::(int list)).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      (Spec ((1::int) - 1) (0::int))))"

abbreviation solver_entail_wit_7_1 :: "bool" where
  "solver_entail_wit_7_1 \<equiv>
    (
(\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      (((Znth v counts 0) = 2) \<longrightarrow>
      (v <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)) |-- (  EX counts_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (v + 1))\<rceil>\<^sub>p &&
  \<lceil>((v + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (cnt + 1))\<rceil>\<^sub>p &&
  \<lceil>((cnt + 1) <= ((v + 1) - 1))\<rceil>\<^sub>p &&
  \<lceil>(Spec ((v + 1) - 1) (cnt + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id834::int. (((1 <= x_id834) & (x_id834 <= n)) \<longrightarrow> (((0 <= (Znth x_id834 counts_2 0)) & ((Znth x_id834 counts_2 0) <= (n - 1))) & ((((Znth x_id834 counts_2 0) = 2) & (AlmostPrime x_id834)) | (((Znth x_id834 counts_2 0) ~= 2) & ~((AlmostPrime x_id834)))))))\<rceil>\<^sub>p
  &&  (IntArray.full &(''ndiv'') (3005::int) counts_2)))))) \<or>
(
(\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      (((Znth v counts 0) = 2) \<longrightarrow>
      (v <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x_id835::int. (((1 <= x_id835) & (x_id835 <= n)) \<longrightarrow> (((0 <= (Znth x_id835 counts 0)) & ((Znth x_id835 counts 0) <= (n - 1))) & ((((Znth x_id835 counts 0) = 2) & (AlmostPrime x_id835)) | (((Znth x_id835 counts 0) ~= 2) & ~((AlmostPrime x_id835))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec ((v + 1) - 1) (cnt + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_7_1_split_goal_1 :: "bool" where
  "solver_entail_wit_7_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      (((Znth v counts 0) = 2) \<longrightarrow>
      (v <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      (Spec ((v + 1) - 1) (cnt + 1))))"

abbreviation solver_entail_wit_7_2 :: "bool" where
  "solver_entail_wit_7_2 \<equiv>
    (
(\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      (((Znth v counts 0) ~= 2) \<longrightarrow>
      (v <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)) |-- (  EX counts_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (v + 1))\<rceil>\<^sub>p &&
  \<lceil>((v + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= cnt)\<rceil>\<^sub>p &&
  \<lceil>(cnt <= ((v + 1) - 1))\<rceil>\<^sub>p &&
  \<lceil>(Spec ((v + 1) - 1) cnt)\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id838::int. (((1 <= x_id838) & (x_id838 <= n)) \<longrightarrow> (((0 <= (Znth x_id838 counts_2 0)) & ((Znth x_id838 counts_2 0) <= (n - 1))) & ((((Znth x_id838 counts_2 0) = 2) & (AlmostPrime x_id838)) | (((Znth x_id838 counts_2 0) ~= 2) & ~((AlmostPrime x_id838)))))))\<rceil>\<^sub>p
  &&  (IntArray.full &(''ndiv'') (3005::int) counts_2)))))) \<or>
(
(\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      (((Znth v counts 0) ~= 2) \<longrightarrow>
      (v <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x_id839::int. (((1 <= x_id839) & (x_id839 <= n)) \<longrightarrow> (((0 <= (Znth x_id839 counts 0)) & ((Znth x_id839 counts 0) <= (n - 1))) & ((((Znth x_id839 counts 0) = 2) & (AlmostPrime x_id839)) | (((Znth x_id839 counts 0) ~= 2) & ~((AlmostPrime x_id839))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec ((v + 1) - 1) cnt)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_7_2_split_goal_1 :: "bool" where
  "solver_entail_wit_7_2_split_goal_1 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      (((Znth v counts 0) ~= 2) \<longrightarrow>
      (v <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      (Spec ((v + 1) - 1) cnt)))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      ((v > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec n cnt)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      ((v > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x_id842::int. (((1 <= x_id842) & (x_id842 <= n)) \<longrightarrow> (((0 <= (Znth x_id842 counts 0)) & ((Znth x_id842 counts 0) <= (n - 1))) & ((((Znth x_id842 counts 0) = 2) & (AlmostPrime x_id842)) | (((Znth x_id842 counts 0) ~= 2) & ~((AlmostPrime x_id842))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec n cnt)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      ((v > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      (Spec n cnt)))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (p::int).
      ((p <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= (n + 1)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id850::int. (((((2 <= q_id850) & (q_id850 < p)) & (\<forall> a_id851::int. (\<forall> b_id852::int. (((2 <= a_id851) & (q_id850 = (a_id851 * b_id852))) \<longrightarrow> (q_id850 <= a_id851))))) & (\<exists> k_id853::int. ((1 <= k_id853) & (x = (q_id850 * k_id853))))) \<longrightarrow> (In q_id850 ps)))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)) |-- (  \<lceil>(p <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id854::int. (((1 <= x_id854) & (x_id854 <= n)) \<longrightarrow> (((0 <= (Znth x_id854 counts 0)) & ((Znth x_id854 counts 0) <= (p - 2))) & (\<exists> ps_id855::(int list). (((((Zlength ps_id855) = (Znth x_id854 counts 0)) & (NoDup ps_id855)) & (\<forall> q_id856::int. ((In q_id856 ps_id855) \<longrightarrow> ((((2 <= q_id856) & (q_id856 < p)) & (\<forall> a_id857::int. (\<forall> b_id858::int. (((2 <= a_id857) & (q_id856 = (a_id857 * b_id858))) \<longrightarrow> (q_id856 <= a_id857))))) & (\<exists> k_id859::int. ((1 <= k_id859) & (x_id854 = (q_id856 * k_id859)))))))) & (\<forall> q_id860::int. (((((2 <= q_id860) & (q_id860 < p)) & (\<forall> a_id861::int. (\<forall> b_id862::int. (((2 <= a_id861) & (q_id860 = (a_id861 * b_id862))) \<longrightarrow> (q_id860 <= a_id861))))) & (\<exists> k_id863::int. ((1 <= k_id863) & (x_id854 = (q_id860 * k_id863))))) \<longrightarrow> (In q_id860 ps_id855))))))))\<rceil>\<^sub>p
  &&  ((&(''ndiv'') + (p * sizeof(INT))) # INT |-> (Znth p counts 0))
  ** (IntArray.missing_i &(''ndiv'') p (0::int) (3005::int) counts)))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (t::int) (p::int) (m::int).
      ((m <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (p = (a * b))) \<longrightarrow> (p <= a)))) \<longrightarrow>
      (p <= m) \<longrightarrow>
      (m <= (n + p)) \<longrightarrow>
      (1 <= t) \<longrightarrow>
      (m = (p * t)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id869::int. (\<forall> b_id870::int. (((2 <= a_id869) & (q = (a_id869 * b_id870))) \<longrightarrow> (q <= a_id869))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id872::int. (((((2 <= q_id872) & (\<forall> a_id873::int. (\<forall> b_id874::int. (((2 <= a_id873) & (q_id872 = (a_id873 * b_id874))) \<longrightarrow> (q_id872 <= a_id873))))) & (\<exists> k_id875::int. ((1 <= k_id875) & (x = (q_id872 * k_id875))))) & ((q_id872 < p) | ((q_id872 = p) & (x < m)))) \<longrightarrow> (In q_id872 ps)))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)) |-- (  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> a_id876::int. (\<forall> b_id877::int. (((2 <= a_id876) & (p = (a_id876 * b_id877))) \<longrightarrow> (p <= a_id876))))\<rceil>\<^sub>p &&
  \<lceil>(p <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= (n + p))\<rceil>\<^sub>p &&
  \<lceil>(1 <= t)\<rceil>\<^sub>p &&
  \<lceil>(m = (p * t))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id878::int. (((1 <= x_id878) & (x_id878 <= n)) \<longrightarrow> (((0 <= (Znth x_id878 counts 0)) & ((Znth x_id878 counts 0) <= (p - 1))) & (\<exists> ps_id879::(int list). (((((Zlength ps_id879) = (Znth x_id878 counts 0)) & (NoDup ps_id879)) & (\<forall> q_id880::int. ((In q_id880 ps_id879) \<longrightarrow> ((((2 <= q_id880) & (\<forall> a_id881::int. (\<forall> b_id882::int. (((2 <= a_id881) & (q_id880 = (a_id881 * b_id882))) \<longrightarrow> (q_id880 <= a_id881))))) & (\<exists> k_id883::int. ((1 <= k_id883) & (x_id878 = (q_id880 * k_id883))))) & ((q_id880 < p) | ((q_id880 = p) & (x_id878 < m))))))) & (\<forall> q_id884::int. (((((2 <= q_id884) & (\<forall> a_id885::int. (\<forall> b_id886::int. (((2 <= a_id885) & (q_id884 = (a_id885 * b_id886))) \<longrightarrow> (q_id884 <= a_id885))))) & (\<exists> k_id887::int. ((1 <= k_id887) & (x_id878 = (q_id884 * k_id887))))) & ((q_id884 < p) | ((q_id884 = p) & (x_id878 < m)))) \<longrightarrow> (In q_id884 ps_id879))))))))\<rceil>\<^sub>p
  &&  ((&(''ndiv'') + (m * sizeof(INT))) # INT |-> (Znth m counts 0))
  ** (IntArray.missing_i &(''ndiv'') m (0::int) (3005::int) counts)))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (t::int) (p::int) (m::int).
      ((m <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (p = (a * b))) \<longrightarrow> (p <= a)))) \<longrightarrow>
      (p <= m) \<longrightarrow>
      (m <= (n + p)) \<longrightarrow>
      (1 <= t) \<longrightarrow>
      (m = (p * t)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id893::int. (\<forall> b_id894::int. (((2 <= a_id893) & (q = (a_id893 * b_id894))) \<longrightarrow> (q <= a_id893))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id896::int. (((((2 <= q_id896) & (\<forall> a_id897::int. (\<forall> b_id898::int. (((2 <= a_id897) & (q_id896 = (a_id897 * b_id898))) \<longrightarrow> (q_id896 <= a_id897))))) & (\<exists> k_id899::int. ((1 <= k_id899) & (x = (q_id896 * k_id899))))) & ((q_id896 < p) | ((q_id896 = p) & (x < m)))) \<longrightarrow> (In q_id896 ps)))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)) |-- (  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> a_id900::int. (\<forall> b_id901::int. (((2 <= a_id900) & (p = (a_id900 * b_id901))) \<longrightarrow> (p <= a_id900))))\<rceil>\<^sub>p &&
  \<lceil>(p <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= (n + p))\<rceil>\<^sub>p &&
  \<lceil>(1 <= t)\<rceil>\<^sub>p &&
  \<lceil>(m = (p * t))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id902::int. (((1 <= x_id902) & (x_id902 <= n)) \<longrightarrow> (((0 <= (Znth x_id902 counts 0)) & ((Znth x_id902 counts 0) <= (p - 1))) & (\<exists> ps_id903::(int list). (((((Zlength ps_id903) = (Znth x_id902 counts 0)) & (NoDup ps_id903)) & (\<forall> q_id904::int. ((In q_id904 ps_id903) \<longrightarrow> ((((2 <= q_id904) & (\<forall> a_id905::int. (\<forall> b_id906::int. (((2 <= a_id905) & (q_id904 = (a_id905 * b_id906))) \<longrightarrow> (q_id904 <= a_id905))))) & (\<exists> k_id907::int. ((1 <= k_id907) & (x_id902 = (q_id904 * k_id907))))) & ((q_id904 < p) | ((q_id904 = p) & (x_id902 < m))))))) & (\<forall> q_id908::int. (((((2 <= q_id908) & (\<forall> a_id909::int. (\<forall> b_id910::int. (((2 <= a_id909) & (q_id908 = (a_id909 * b_id910))) \<longrightarrow> (q_id908 <= a_id909))))) & (\<exists> k_id911::int. ((1 <= k_id911) & (x_id902 = (q_id908 * k_id911))))) & ((q_id908 < p) | ((q_id908 = p) & (x_id902 < m)))) \<longrightarrow> (In q_id908 ps_id903))))))))\<rceil>\<^sub>p
  &&  ((&(''ndiv'') + (m * sizeof(INT))) # INT |->_)
  ** (IntArray.missing_i &(''ndiv'') m (0::int) (3005::int) counts)))))"

abbreviation solver_partial_solve_wit_4 :: "bool" where
  "solver_partial_solve_wit_4 \<equiv>
    (\<forall> (n::int) (counts::(int list)) (v::int) (cnt::int).
      ((v <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (1 <= v) \<longrightarrow>
      (v <= (n + 1)) \<longrightarrow>
      (0 <= cnt) \<longrightarrow>
      (cnt <= (v - 1)) \<longrightarrow>
      (Spec (v - 1) cnt) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  (IntArray.full &(''ndiv'') (3005::int) counts)) |-- (  \<lceil>(v <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= v)\<rceil>\<^sub>p &&
  \<lceil>(v <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= cnt)\<rceil>\<^sub>p &&
  \<lceil>(cnt <= (v - 1))\<rceil>\<^sub>p &&
  \<lceil>(Spec (v - 1) cnt)\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id913::int. (((1 <= x_id913) & (x_id913 <= n)) \<longrightarrow> (((0 <= (Znth x_id913 counts 0)) & ((Znth x_id913 counts 0) <= (n - 1))) & ((((Znth x_id913 counts 0) = 2) & (AlmostPrime x_id913)) | (((Znth x_id913 counts 0) ~= 2) & ~((AlmostPrime x_id913)))))))\<rceil>\<^sub>p
  &&  ((&(''ndiv'') + (v * sizeof(INT))) # INT |-> (Znth v counts 0))
  ** (IntArray.missing_i &(''ndiv'') v (0::int) (3005::int) counts)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "Spec", "AlmostPrime", "replace_Znth", "List.ListMem", "List.distinct", "Zlength", "repeat_Z", "IntArray.full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P008_26A_almost_prime_goal_Operations 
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
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_entail_wit_3: "solver_entail_wit_3"
  and proof_of_solver_entail_wit_4: "solver_entail_wit_4"
  and proof_of_solver_entail_wit_5_1: "solver_entail_wit_5_1"
  and proof_of_solver_entail_wit_5_2: "solver_entail_wit_5_2"
  and proof_of_solver_entail_wit_6: "solver_entail_wit_6"
  and proof_of_solver_entail_wit_7_1: "solver_entail_wit_7_1"
  and proof_of_solver_entail_wit_7_2: "solver_entail_wit_7_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"
  and proof_of_solver_partial_solve_wit_4: "solver_partial_solve_wit_4"

end
