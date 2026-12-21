theory P008_26A_almost_prime_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P008_26A_almost_prime_lib"
begin

named_theorems P008_26A_almost_prime_goal_vc_proofs "Primary VC proofs"

locale P008_26A_almost_prime_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

local_setup \<open>Printer_External_Syntax.bind [("In", "List.ListMem"), ("NoDup", "List.distinct")]\<close>

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # INT |->_)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) (repeat_Z (0::int) (3005::int) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id506::int. (((((2 <= q_id506) & (q_id506 < p)) & (\<forall> a_id507::int. (\<forall> b_id508::int. (((2 <= a_id507) & (q_id506 = (a_id507 * b_id508))) \<longrightarrow> (q_id506 <= a_id507))))) & (\<exists> k_id509::int. ((1 <= k_id509) & (x = (q_id506 * k_id509))))) \<longrightarrow> (In q_id506 ps)))))))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id515::int. (\<forall> b_id516::int. (((2 <= a_id515) & (q = (a_id515 * b_id516))) \<longrightarrow> (q <= a_id515))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id518::int. (((((2 <= q_id518) & (\<forall> a_id519::int. (\<forall> b_id520::int. (((2 <= a_id519) & (q_id518 = (a_id519 * b_id520))) \<longrightarrow> (q_id518 <= a_id519))))) & (\<exists> k_id521::int. ((1 <= k_id521) & (x = (q_id518 * k_id521))))) & ((q_id518 < p) | ((q_id518 = p) & (x < m)))) \<longrightarrow> (In q_id518 ps)))))))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) (replace_Znth m ((Znth m counts 0) + 1) counts :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)) |-- (  \<lceil>((m + p) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id527::int. (\<forall> b_id528::int. (((2 <= a_id527) & (q = (a_id527 * b_id528))) \<longrightarrow> (q <= a_id527))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id530::int. (((((2 <= q_id530) & (\<forall> a_id531::int. (\<forall> b_id532::int. (((2 <= a_id531) & (q_id530 = (a_id531 * b_id532))) \<longrightarrow> (q_id530 <= a_id531))))) & (\<exists> k_id533::int. ((1 <= k_id533) & (x = (q_id530 * k_id533))))) & ((q_id530 < p) | ((q_id530 = p) & (x < m)))) \<longrightarrow> (In q_id530 ps)))))))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)) |-- (  \<lceil>(((Znth m counts 0) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id539::int. (\<forall> b_id540::int. (((2 <= a_id539) & (q = (a_id539 * b_id540))) \<longrightarrow> (q <= a_id539))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id542::int. (((((2 <= q_id542) & (\<forall> a_id543::int. (\<forall> b_id544::int. (((2 <= a_id543) & (q_id542 = (a_id543 * b_id544))) \<longrightarrow> (q_id542 <= a_id543))))) & (\<exists> k_id545::int. ((1 <= k_id545) & (x = (q_id542 * k_id545))))) & ((q_id542 < p) | ((q_id542 = p) & (x < m)))) \<longrightarrow> (In q_id542 ps)))))))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id551::int. (\<forall> b_id552::int. (((2 <= a_id551) & (q = (a_id551 * b_id552))) \<longrightarrow> (q <= a_id551))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id554::int. (((((2 <= q_id554) & (\<forall> a_id555::int. (\<forall> b_id556::int. (((2 <= a_id555) & (q_id554 = (a_id555 * b_id556))) \<longrightarrow> (q_id554 <= a_id555))))) & (\<exists> k_id557::int. ((1 <= k_id557) & (x = (q_id554 * k_id557))))) & ((q_id554 < p) | ((q_id554 = p) & (x < m)))) \<longrightarrow> (In q_id554 ps)))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)) |-- (  \<lceil>((p + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id563::int. (\<forall> b_id564::int. (((2 <= a_id563) & (q = (a_id563 * b_id564))) \<longrightarrow> (q <= a_id563))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id566::int. (((((2 <= q_id566) & (\<forall> a_id567::int. (\<forall> b_id568::int. (((2 <= a_id567) & (q_id566 = (a_id567 * b_id568))) \<longrightarrow> (q_id566 <= a_id567))))) & (\<exists> k_id569::int. ((1 <= k_id569) & (x = (q_id566 * k_id569))))) & ((q_id566 < p) | ((q_id566 = p) & (x < m)))) \<longrightarrow> (In q_id566 ps)))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id576::int. (((((2 <= q_id576) & (q_id576 < p)) & (\<forall> a_id577::int. (\<forall> b_id578::int. (((2 <= a_id577) & (q_id576 = (a_id577 * b_id578))) \<longrightarrow> (q_id576 <= a_id577))))) & (\<exists> k_id579::int. ((1 <= k_id579) & (x = (q_id576 * k_id579))))) \<longrightarrow> (In q_id576 ps)))))))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)) |-- (  \<lceil>((p + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id586::int. (((((2 <= q_id586) & (q_id586 < p)) & (\<forall> a_id587::int. (\<forall> b_id588::int. (((2 <= a_id587) & (q_id586 = (a_id587 * b_id588))) \<longrightarrow> (q_id586 <= a_id587))))) & (\<exists> k_id589::int. ((1 <= k_id589) & (x = (q_id586 * k_id589))))) \<longrightarrow> (In q_id586 ps)))))))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (n::int) (counts::(int list)).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''cnt'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (n::int) (counts::(int list)).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''v'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> v)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> v)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)) |-- (  \<lceil>((cnt + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> v)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> v)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> (cnt + 1))) |-- (  \<lceil>((v + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> v)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> (cnt + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> v)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)) |-- (  \<lceil>((v + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''v'') # INT |-> v)
  ** ((cenv_variable_address qcp_selected_env ''cnt'') # INT |-> cnt)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) (repeat_Z (0::int) (3005::int) :: (int list)))) |-- (  EX counts::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>((2::int) <= 2)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (2 - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < 2)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id605::int. (((((2 <= q_id605) & (q_id605 < 2)) & (\<forall> a_id606::int. (\<forall> b_id607::int. (((2 <= a_id606) & (q_id605 = (a_id606 * b_id607))) \<longrightarrow> (q_id605 <= a_id606))))) & (\<exists> k_id608::int. ((1 <= k_id608) & (x = (q_id605 * k_id608))))) \<longrightarrow> (In q_id605 ps))))))))\<rceil>\<^sub>p
  &&  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)))))) \<or>
(
(\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> x_id609::int. (((1 <= x_id609) & (x_id609 <= n)) \<longrightarrow> (((0 <= (Znth x_id609 (repeat_Z (0::int) (3005::int) :: (int list)) 0)) & ((Znth x_id609 (repeat_Z (0::int) (3005::int) :: (int list)) 0) <= (2 - 2))) & (\<exists> ps_id610::(int list). (((((Zlength ps_id610) = (Znth x_id609 (repeat_Z (0::int) (3005::int) :: (int list)) 0)) & (NoDup ps_id610)) & (\<forall> q_id611::int. ((In q_id611 ps_id610) \<longrightarrow> ((((2 <= q_id611) & (q_id611 < 2)) & (\<forall> a_id612::int. (\<forall> b_id613::int. (((2 <= a_id612) & (q_id611 = (a_id612 * b_id613))) \<longrightarrow> (q_id611 <= a_id612))))) & (\<exists> k_id614::int. ((1 <= k_id614) & (x_id609 = (q_id611 * k_id614)))))))) & (\<forall> q_id615::int. (((((2 <= q_id615) & (q_id615 < 2)) & (\<forall> a_id616::int. (\<forall> b_id617::int. (((2 <= a_id616) & (q_id615 = (a_id616 * b_id617))) \<longrightarrow> (q_id615 <= a_id616))))) & (\<exists> k_id618::int. ((1 <= k_id618) & (x_id609 = (q_id615 * k_id618))))) \<longrightarrow> (In q_id615 ps_id610))))))))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (repeat_Z (0::int) (3005::int) :: (int list))) = 3005)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x (repeat_Z (0::int) (3005::int) :: (int list)) 0)) & ((Znth x (repeat_Z (0::int) (3005::int) :: (int list)) 0) <= (2 - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x (repeat_Z (0::int) (3005::int) :: (int list)) 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < 2)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id625::int. (((((2 <= q_id625) & (q_id625 < 2)) & (\<forall> a_id626::int. (\<forall> b_id627::int. (((2 <= a_id626) & (q_id625 = (a_id626 * b_id627))) \<longrightarrow> (q_id625 <= a_id626))))) & (\<exists> k_id628::int. ((1 <= k_id628) & (x = (q_id625 * k_id628))))) \<longrightarrow> (In q_id625 ps))))))))))"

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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id635::int. (((((2 <= q_id635) & (q_id635 < p)) & (\<forall> a_id636::int. (\<forall> b_id637::int. (((2 <= a_id636) & (q_id635 = (a_id636 * b_id637))) \<longrightarrow> (q_id635 <= a_id636))))) & (\<exists> k_id638::int. ((1 <= k_id638) & (x = (q_id635 * k_id638))))) \<longrightarrow> (In q_id635 ps)))))))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)) |-- (  EX counts_2::(int list). EX t::int.
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> a_id639::int. (\<forall> b_id640::int. (((2 <= a_id639) & (p = (a_id639 * b_id640))) \<longrightarrow> (p <= a_id639))))\<rceil>\<^sub>p &&
  \<lceil>(p <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= (n + p))\<rceil>\<^sub>p &&
  \<lceil>(1 <= t)\<rceil>\<^sub>p &&
  \<lceil>(p = (p * t))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id641::int. (((1 <= x_id641) & (x_id641 <= n)) \<longrightarrow> (((0 <= (Znth x_id641 counts_2 0)) & ((Znth x_id641 counts_2 0) <= (p - 1))) & (\<exists> ps_id642::(int list). (((((Zlength ps_id642) = (Znth x_id641 counts_2 0)) & (NoDup ps_id642)) & (\<forall> q_id643::int. ((In q_id643 ps_id642) \<longrightarrow> ((((2 <= q_id643) & (\<forall> a_id644::int. (\<forall> b_id645::int. (((2 <= a_id644) & (q_id643 = (a_id644 * b_id645))) \<longrightarrow> (q_id643 <= a_id644))))) & (\<exists> k_id646::int. ((1 <= k_id646) & (x_id641 = (q_id643 * k_id646))))) & ((q_id643 < p) | ((q_id643 = p) & (x_id641 < p))))))) & (\<forall> q_id647::int. (((((2 <= q_id647) & (\<forall> a_id648::int. (\<forall> b_id649::int. (((2 <= a_id648) & (q_id647 = (a_id648 * b_id649))) \<longrightarrow> (q_id647 <= a_id648))))) & (\<exists> k_id650::int. ((1 <= k_id650) & (x_id641 = (q_id647 * k_id650))))) & ((q_id647 < p) | ((q_id647 = p) & (x_id641 < p)))) \<longrightarrow> (In q_id647 ps_id642))))))))\<rceil>\<^sub>p
  &&  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts_2)))))) \<or>
(
(\<forall> (n::int) (counts::(int list)) (p::int).
      (((Znth p counts 0) = 0) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= (n + 1)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x_id651::int. (((1 <= x_id651) & (x_id651 <= n)) \<longrightarrow> (((0 <= (Znth x_id651 counts 0)) & ((Znth x_id651 counts 0) <= (p - 2))) & (\<exists> ps_id652::(int list). (((((Zlength ps_id652) = (Znth x_id651 counts 0)) & (NoDup ps_id652)) & (\<forall> q_id653::int. ((In q_id653 ps_id652) \<longrightarrow> ((((2 <= q_id653) & (q_id653 < p)) & (\<forall> a_id654::int. (\<forall> b_id655::int. (((2 <= a_id654) & (q_id653 = (a_id654 * b_id655))) \<longrightarrow> (q_id653 <= a_id654))))) & (\<exists> k_id656::int. ((1 <= k_id656) & (x_id651 = (q_id653 * k_id656)))))))) & (\<forall> q_id657::int. (((((2 <= q_id657) & (q_id657 < p)) & (\<forall> a_id658::int. (\<forall> b_id659::int. (((2 <= a_id658) & (q_id657 = (a_id658 * b_id659))) \<longrightarrow> (q_id657 <= a_id658))))) & (\<exists> k_id660::int. ((1 <= k_id660) & (x_id651 = (q_id657 * k_id660))))) \<longrightarrow> (In q_id657 ps_id652)))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX t::int.
  \<lceil>(\<forall> a_id661::int. (\<forall> b_id662::int. (((2 <= a_id661) & (p = (a_id661 * b_id662))) \<longrightarrow> (p <= a_id661))))\<rceil>\<^sub>p &&
  \<lceil>(p <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= (n + p))\<rceil>\<^sub>p &&
  \<lceil>(1 <= t)\<rceil>\<^sub>p &&
  \<lceil>(p = (p * t))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id663::int. (((1 <= x_id663) & (x_id663 <= n)) \<longrightarrow> (((0 <= (Znth x_id663 counts 0)) & ((Znth x_id663 counts 0) <= (p - 1))) & (\<exists> ps_id664::(int list). (((((Zlength ps_id664) = (Znth x_id663 counts 0)) & (NoDup ps_id664)) & (\<forall> q_id665::int. ((In q_id665 ps_id664) \<longrightarrow> ((((2 <= q_id665) & (\<forall> a_id666::int. (\<forall> b_id667::int. (((2 <= a_id666) & (q_id665 = (a_id666 * b_id667))) \<longrightarrow> (q_id665 <= a_id666))))) & (\<exists> k_id668::int. ((1 <= k_id668) & (x_id663 = (q_id665 * k_id668))))) & ((q_id665 < p) | ((q_id665 = p) & (x_id663 < p))))))) & (\<forall> q_id669::int. (((((2 <= q_id669) & (\<forall> a_id670::int. (\<forall> b_id671::int. (((2 <= a_id670) & (q_id669 = (a_id670 * b_id671))) \<longrightarrow> (q_id669 <= a_id670))))) & (\<exists> k_id672::int. ((1 <= k_id672) & (x_id663 = (q_id669 * k_id672))))) & ((q_id669 < p) | ((q_id669 = p) & (x_id663 < p)))) \<longrightarrow> (In q_id669 ps_id664))))))))\<rceil>\<^sub>p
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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id678::int. (\<forall> b_id679::int. (((2 <= a_id678) & (q = (a_id678 * b_id679))) \<longrightarrow> (q <= a_id678))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id681::int. (((((2 <= q_id681) & (\<forall> a_id682::int. (\<forall> b_id683::int. (((2 <= a_id682) & (q_id681 = (a_id682 * b_id683))) \<longrightarrow> (q_id681 <= a_id682))))) & (\<exists> k_id684::int. ((1 <= k_id684) & (x = (q_id681 * k_id684))))) & ((q_id681 < p) | ((q_id681 = p) & (x < m)))) \<longrightarrow> (In q_id681 ps)))))))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) (replace_Znth m ((Znth m counts 0) + 1) counts :: (int list)))) |-- (  EX counts_2::(int list). EX t_2::int.
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> a_id685::int. (\<forall> b_id686::int. (((2 <= a_id685) & (p = (a_id685 * b_id686))) \<longrightarrow> (p <= a_id685))))\<rceil>\<^sub>p &&
  \<lceil>(p <= (m + p))\<rceil>\<^sub>p &&
  \<lceil>((m + p) <= (n + p))\<rceil>\<^sub>p &&
  \<lceil>(1 <= t_2)\<rceil>\<^sub>p &&
  \<lceil>((m + p) = (p * t_2))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id687::int. (((1 <= x_id687) & (x_id687 <= n)) \<longrightarrow> (((0 <= (Znth x_id687 counts_2 0)) & ((Znth x_id687 counts_2 0) <= (p - 1))) & (\<exists> ps_id688::(int list). (((((Zlength ps_id688) = (Znth x_id687 counts_2 0)) & (NoDup ps_id688)) & (\<forall> q_id689::int. ((In q_id689 ps_id688) \<longrightarrow> ((((2 <= q_id689) & (\<forall> a_id690::int. (\<forall> b_id691::int. (((2 <= a_id690) & (q_id689 = (a_id690 * b_id691))) \<longrightarrow> (q_id689 <= a_id690))))) & (\<exists> k_id692::int. ((1 <= k_id692) & (x_id687 = (q_id689 * k_id692))))) & ((q_id689 < p) | ((q_id689 = p) & (x_id687 < (m + p)))))))) & (\<forall> q_id693::int. (((((2 <= q_id693) & (\<forall> a_id694::int. (\<forall> b_id695::int. (((2 <= a_id694) & (q_id693 = (a_id694 * b_id695))) \<longrightarrow> (q_id693 <= a_id694))))) & (\<exists> k_id696::int. ((1 <= k_id696) & (x_id687 = (q_id693 * k_id696))))) & ((q_id693 < p) | ((q_id693 = p) & (x_id687 < (m + p))))) \<longrightarrow> (In q_id693 ps_id688))))))))\<rceil>\<^sub>p
  &&  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts_2)))))) \<or>
(
(\<forall> (n::int) (counts::(int list)) (t::int) (p::int) (m::int).
      ((m <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (\<forall> a_id697::int. (\<forall> b_id698::int. (((2 <= a_id697) & (p = (a_id697 * b_id698))) \<longrightarrow> (p <= a_id697)))) \<longrightarrow>
      (p <= m) \<longrightarrow>
      (m <= (n + p)) \<longrightarrow>
      (1 <= t) \<longrightarrow>
      (m = (p * t)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x_id699::int. (((1 <= x_id699) & (x_id699 <= n)) \<longrightarrow> (((0 <= (Znth x_id699 counts 0)) & ((Znth x_id699 counts 0) <= (p - 1))) & (\<exists> ps_id700::(int list). (((((Zlength ps_id700) = (Znth x_id699 counts 0)) & (NoDup ps_id700)) & (\<forall> q_id701::int. ((In q_id701 ps_id700) \<longrightarrow> ((((2 <= q_id701) & (\<forall> a_id702::int. (\<forall> b_id703::int. (((2 <= a_id702) & (q_id701 = (a_id702 * b_id703))) \<longrightarrow> (q_id701 <= a_id702))))) & (\<exists> k_id704::int. ((1 <= k_id704) & (x_id699 = (q_id701 * k_id704))))) & ((q_id701 < p) | ((q_id701 = p) & (x_id699 < m))))))) & (\<forall> q_id705::int. (((((2 <= q_id705) & (\<forall> a_id706::int. (\<forall> b_id707::int. (((2 <= a_id706) & (q_id705 = (a_id706 * b_id707))) \<longrightarrow> (q_id705 <= a_id706))))) & (\<exists> k_id708::int. ((1 <= k_id708) & (x_id699 = (q_id705 * k_id708))))) & ((q_id705 < p) | ((q_id705 = p) & (x_id699 < m)))) \<longrightarrow> (In q_id705 ps_id700)))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX t_2::int.
  \<lceil>(p <= ((p * t) + p))\<rceil>\<^sub>p &&
  \<lceil>(((p * t) + p) <= (n + p))\<rceil>\<^sub>p &&
  \<lceil>(1 <= t_2)\<rceil>\<^sub>p &&
  \<lceil>(((p * t) + p) = (p * t_2))\<rceil>\<^sub>p &&
  \<lceil>((Zlength (replace_Znth (p * t) ((Znth (p * t) counts 0) + 1) counts :: (int list))) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id709::int. (((1 <= x_id709) & (x_id709 <= n)) \<longrightarrow> (((0 <= (Znth x_id709 (replace_Znth (p * t) ((Znth (p * t) counts 0) + 1) counts :: (int list)) 0)) & ((Znth x_id709 (replace_Znth (p * t) ((Znth (p * t) counts 0) + 1) counts :: (int list)) 0) <= (p - 1))) & (\<exists> ps_id710::(int list). (((((Zlength ps_id710) = (Znth x_id709 (replace_Znth (p * t) ((Znth (p * t) counts 0) + 1) counts :: (int list)) 0)) & (NoDup ps_id710)) & (\<forall> q_id711::int. ((In q_id711 ps_id710) \<longrightarrow> ((((2 <= q_id711) & (\<forall> a_id712::int. (\<forall> b_id713::int. (((2 <= a_id712) & (q_id711 = (a_id712 * b_id713))) \<longrightarrow> (q_id711 <= a_id712))))) & (\<exists> k_id714::int. ((1 <= k_id714) & (x_id709 = (q_id711 * k_id714))))) & ((q_id711 < p) | ((q_id711 = p) & (x_id709 < ((p * t) + p)))))))) & (\<forall> q_id715::int. (((((2 <= q_id715) & (\<forall> a_id716::int. (\<forall> b_id717::int. (((2 <= a_id716) & (q_id715 = (a_id716 * b_id717))) \<longrightarrow> (q_id715 <= a_id716))))) & (\<exists> k_id718::int. ((1 <= k_id718) & (x_id709 = (q_id715 * k_id718))))) & ((q_id715 < p) | ((q_id715 = p) & (x_id709 < ((p * t) + p))))) \<longrightarrow> (In q_id715 ps_id710))))))))\<rceil>\<^sub>p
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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id725::int. (((((2 <= q_id725) & (q_id725 < p)) & (\<forall> a_id726::int. (\<forall> b_id727::int. (((2 <= a_id726) & (q_id725 = (a_id726 * b_id727))) \<longrightarrow> (q_id725 <= a_id726))))) & (\<exists> k_id728::int. ((1 <= k_id728) & (x = (q_id725 * k_id728))))) \<longrightarrow> (In q_id725 ps)))))))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)) |-- (  EX counts_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id729::int. (((1 <= x_id729) & (x_id729 <= n)) \<longrightarrow> (((0 <= (Znth x_id729 counts_2 0)) & ((Znth x_id729 counts_2 0) <= (n - 1))) & ((((Znth x_id729 counts_2 0) = 2) & (AlmostPrime x_id729)) | (((Znth x_id729 counts_2 0) ~= 2) & ~((AlmostPrime x_id729)))))))\<rceil>\<^sub>p
  &&  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts_2)))))) \<or>
(
(\<forall> (n::int) (counts::(int list)) (p::int).
      ((p > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= (n + 1)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x_id730::int. (((1 <= x_id730) & (x_id730 <= n)) \<longrightarrow> (((0 <= (Znth x_id730 counts 0)) & ((Znth x_id730 counts 0) <= (p - 2))) & (\<exists> ps_id731::(int list). (((((Zlength ps_id731) = (Znth x_id730 counts 0)) & (NoDup ps_id731)) & (\<forall> q_id732::int. ((In q_id732 ps_id731) \<longrightarrow> ((((2 <= q_id732) & (q_id732 < p)) & (\<forall> a_id733::int. (\<forall> b_id734::int. (((2 <= a_id733) & (q_id732 = (a_id733 * b_id734))) \<longrightarrow> (q_id732 <= a_id733))))) & (\<exists> k_id735::int. ((1 <= k_id735) & (x_id730 = (q_id732 * k_id735)))))))) & (\<forall> q_id736::int. (((((2 <= q_id736) & (q_id736 < p)) & (\<forall> a_id737::int. (\<forall> b_id738::int. (((2 <= a_id737) & (q_id736 = (a_id737 * b_id738))) \<longrightarrow> (q_id736 <= a_id737))))) & (\<exists> k_id739::int. ((1 <= k_id739) & (x_id730 = (q_id736 * k_id739))))) \<longrightarrow> (In q_id736 ps_id731)))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> x_id740::int. (((1 <= x_id740) & (x_id740 <= n)) \<longrightarrow> (((0 <= (Znth x_id740 counts 0)) & ((Znth x_id740 counts 0) <= (n - 1))) & ((((Znth x_id740 counts 0) = 2) & (AlmostPrime x_id740)) | (((Znth x_id740 counts 0) ~= 2) & ~((AlmostPrime x_id740)))))))\<rceil>\<^sub>p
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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id747::int. (((((2 <= q_id747) & (q_id747 < p)) & (\<forall> a_id748::int. (\<forall> b_id749::int. (((2 <= a_id748) & (q_id747 = (a_id748 * b_id749))) \<longrightarrow> (q_id747 <= a_id748))))) & (\<exists> k_id750::int. ((1 <= k_id750) & (x = (q_id747 * k_id750))))) \<longrightarrow> (In q_id747 ps)))))))) \<longrightarrow>
      (\<forall> x_id751::int. (((1 <= x_id751) & (x_id751 <= n)) \<longrightarrow> (((0 <= (Znth x_id751 counts 0)) & ((Znth x_id751 counts 0) <= (n - 1))) & ((((Znth x_id751 counts 0) = 2) & (AlmostPrime x_id751)) | (((Znth x_id751 counts 0) ~= 2) & ~((AlmostPrime x_id751)))))))))"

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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id757::int. (\<forall> b_id758::int. (((2 <= a_id757) & (q = (a_id757 * b_id758))) \<longrightarrow> (q <= a_id757))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id760::int. (((((2 <= q_id760) & (\<forall> a_id761::int. (\<forall> b_id762::int. (((2 <= a_id761) & (q_id760 = (a_id761 * b_id762))) \<longrightarrow> (q_id760 <= a_id761))))) & (\<exists> k_id763::int. ((1 <= k_id763) & (x = (q_id760 * k_id763))))) & ((q_id760 < p) | ((q_id760 = p) & (x < m)))) \<longrightarrow> (In q_id760 ps)))))))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)) |-- (  EX counts_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (p + 1))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id764::int. (((1 <= x_id764) & (x_id764 <= n)) \<longrightarrow> (((0 <= (Znth x_id764 counts_2 0)) & ((Znth x_id764 counts_2 0) <= ((p + 1) - 2))) & (\<exists> ps_id765::(int list). (((((Zlength ps_id765) = (Znth x_id764 counts_2 0)) & (NoDup ps_id765)) & (\<forall> q_id766::int. ((In q_id766 ps_id765) \<longrightarrow> ((((2 <= q_id766) & (q_id766 < (p + 1))) & (\<forall> a_id767::int. (\<forall> b_id768::int. (((2 <= a_id767) & (q_id766 = (a_id767 * b_id768))) \<longrightarrow> (q_id766 <= a_id767))))) & (\<exists> k_id769::int. ((1 <= k_id769) & (x_id764 = (q_id766 * k_id769)))))))) & (\<forall> q_id770::int. (((((2 <= q_id770) & (q_id770 < (p + 1))) & (\<forall> a_id771::int. (\<forall> b_id772::int. (((2 <= a_id771) & (q_id770 = (a_id771 * b_id772))) \<longrightarrow> (q_id770 <= a_id771))))) & (\<exists> k_id773::int. ((1 <= k_id773) & (x_id764 = (q_id770 * k_id773))))) \<longrightarrow> (In q_id770 ps_id765))))))))\<rceil>\<^sub>p
  &&  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts_2)))))) \<or>
(
(\<forall> (n::int) (counts::(int list)) (t::int) (p::int) (m::int).
      ((m > n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (\<forall> a_id774::int. (\<forall> b_id775::int. (((2 <= a_id774) & (p = (a_id774 * b_id775))) \<longrightarrow> (p <= a_id774)))) \<longrightarrow>
      (p <= m) \<longrightarrow>
      (m <= (n + p)) \<longrightarrow>
      (1 <= t) \<longrightarrow>
      (m = (p * t)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x_id776::int. (((1 <= x_id776) & (x_id776 <= n)) \<longrightarrow> (((0 <= (Znth x_id776 counts 0)) & ((Znth x_id776 counts 0) <= (p - 1))) & (\<exists> ps_id777::(int list). (((((Zlength ps_id777) = (Znth x_id776 counts 0)) & (NoDup ps_id777)) & (\<forall> q_id778::int. ((In q_id778 ps_id777) \<longrightarrow> ((((2 <= q_id778) & (\<forall> a_id779::int. (\<forall> b_id780::int. (((2 <= a_id779) & (q_id778 = (a_id779 * b_id780))) \<longrightarrow> (q_id778 <= a_id779))))) & (\<exists> k_id781::int. ((1 <= k_id781) & (x_id776 = (q_id778 * k_id781))))) & ((q_id778 < p) | ((q_id778 = p) & (x_id776 < m))))))) & (\<forall> q_id782::int. (((((2 <= q_id782) & (\<forall> a_id783::int. (\<forall> b_id784::int. (((2 <= a_id783) & (q_id782 = (a_id783 * b_id784))) \<longrightarrow> (q_id782 <= a_id783))))) & (\<exists> k_id785::int. ((1 <= k_id785) & (x_id776 = (q_id782 * k_id785))))) & ((q_id782 < p) | ((q_id782 = p) & (x_id776 < m)))) \<longrightarrow> (In q_id782 ps_id777)))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> x_id786::int. (((1 <= x_id786) & (x_id786 <= n)) \<longrightarrow> (((0 <= (Znth x_id786 counts 0)) & ((Znth x_id786 counts 0) <= ((p + 1) - 2))) & (\<exists> ps_id787::(int list). (((((Zlength ps_id787) = (Znth x_id786 counts 0)) & (NoDup ps_id787)) & (\<forall> q_id788::int. ((In q_id788 ps_id787) \<longrightarrow> ((((2 <= q_id788) & (q_id788 < (p + 1))) & (\<forall> a_id789::int. (\<forall> b_id790::int. (((2 <= a_id789) & (q_id788 = (a_id789 * b_id790))) \<longrightarrow> (q_id788 <= a_id789))))) & (\<exists> k_id791::int. ((1 <= k_id791) & (x_id786 = (q_id788 * k_id791)))))))) & (\<forall> q_id792::int. (((((2 <= q_id792) & (q_id792 < (p + 1))) & (\<forall> a_id793::int. (\<forall> b_id794::int. (((2 <= a_id793) & (q_id792 = (a_id793 * b_id794))) \<longrightarrow> (q_id792 <= a_id793))))) & (\<exists> k_id795::int. ((1 <= k_id795) & (x_id786 = (q_id792 * k_id795))))) \<longrightarrow> (In q_id792 ps_id787))))))))\<rceil>\<^sub>p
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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id801::int. (\<forall> b_id802::int. (((2 <= a_id801) & (q = (a_id801 * b_id802))) \<longrightarrow> (q <= a_id801))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id804::int. (((((2 <= q_id804) & (\<forall> a_id805::int. (\<forall> b_id806::int. (((2 <= a_id805) & (q_id804 = (a_id805 * b_id806))) \<longrightarrow> (q_id804 <= a_id805))))) & (\<exists> k_id807::int. ((1 <= k_id807) & (x = (q_id804 * k_id807))))) & ((q_id804 < p) | ((q_id804 = p) & (x < m)))) \<longrightarrow> (In q_id804 ps)))))))) \<longrightarrow>
      (\<forall> x_id808::int. (((1 <= x_id808) & (x_id808 <= n)) \<longrightarrow> (((0 <= (Znth x_id808 counts 0)) & ((Znth x_id808 counts 0) <= ((p + 1) - 2))) & (\<exists> ps_id809::(int list). (((((Zlength ps_id809) = (Znth x_id808 counts 0)) & (NoDup ps_id809)) & (\<forall> q_id810::int. ((In q_id810 ps_id809) \<longrightarrow> ((((2 <= q_id810) & (q_id810 < (p + 1))) & (\<forall> a_id811::int. (\<forall> b_id812::int. (((2 <= a_id811) & (q_id810 = (a_id811 * b_id812))) \<longrightarrow> (q_id810 <= a_id811))))) & (\<exists> k_id813::int. ((1 <= k_id813) & (x_id808 = (q_id810 * k_id813)))))))) & (\<forall> q_id814::int. (((((2 <= q_id814) & (q_id814 < (p + 1))) & (\<forall> a_id815::int. (\<forall> b_id816::int. (((2 <= a_id815) & (q_id814 = (a_id815 * b_id816))) \<longrightarrow> (q_id814 <= a_id815))))) & (\<exists> k_id817::int. ((1 <= k_id817) & (x_id808 = (q_id814 * k_id817))))) \<longrightarrow> (In q_id814 ps_id809))))))))))"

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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id824::int. (((((2 <= q_id824) & (q_id824 < p)) & (\<forall> a_id825::int. (\<forall> b_id826::int. (((2 <= a_id825) & (q_id824 = (a_id825 * b_id826))) \<longrightarrow> (q_id824 <= a_id825))))) & (\<exists> k_id827::int. ((1 <= k_id827) & (x = (q_id824 * k_id827))))) \<longrightarrow> (In q_id824 ps)))))))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)) |-- (  EX counts_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= (p + 1))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id828::int. (((1 <= x_id828) & (x_id828 <= n)) \<longrightarrow> (((0 <= (Znth x_id828 counts_2 0)) & ((Znth x_id828 counts_2 0) <= ((p + 1) - 2))) & (\<exists> ps_id829::(int list). (((((Zlength ps_id829) = (Znth x_id828 counts_2 0)) & (NoDup ps_id829)) & (\<forall> q_id830::int. ((In q_id830 ps_id829) \<longrightarrow> ((((2 <= q_id830) & (q_id830 < (p + 1))) & (\<forall> a_id831::int. (\<forall> b_id832::int. (((2 <= a_id831) & (q_id830 = (a_id831 * b_id832))) \<longrightarrow> (q_id830 <= a_id831))))) & (\<exists> k_id833::int. ((1 <= k_id833) & (x_id828 = (q_id830 * k_id833)))))))) & (\<forall> q_id834::int. (((((2 <= q_id834) & (q_id834 < (p + 1))) & (\<forall> a_id835::int. (\<forall> b_id836::int. (((2 <= a_id835) & (q_id834 = (a_id835 * b_id836))) \<longrightarrow> (q_id834 <= a_id835))))) & (\<exists> k_id837::int. ((1 <= k_id837) & (x_id828 = (q_id834 * k_id837))))) \<longrightarrow> (In q_id834 ps_id829))))))))\<rceil>\<^sub>p
  &&  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts_2)))))) \<or>
(
(\<forall> (n::int) (counts::(int list)) (p::int).
      (((Znth p counts 0) ~= 0) \<longrightarrow>
      (p <= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      (2 <= p) \<longrightarrow>
      (p <= (n + 1)) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x_id838::int. (((1 <= x_id838) & (x_id838 <= n)) \<longrightarrow> (((0 <= (Znth x_id838 counts 0)) & ((Znth x_id838 counts 0) <= (p - 2))) & (\<exists> ps_id839::(int list). (((((Zlength ps_id839) = (Znth x_id838 counts 0)) & (NoDup ps_id839)) & (\<forall> q_id840::int. ((In q_id840 ps_id839) \<longrightarrow> ((((2 <= q_id840) & (q_id840 < p)) & (\<forall> a_id841::int. (\<forall> b_id842::int. (((2 <= a_id841) & (q_id840 = (a_id841 * b_id842))) \<longrightarrow> (q_id840 <= a_id841))))) & (\<exists> k_id843::int. ((1 <= k_id843) & (x_id838 = (q_id840 * k_id843)))))))) & (\<forall> q_id844::int. (((((2 <= q_id844) & (q_id844 < p)) & (\<forall> a_id845::int. (\<forall> b_id846::int. (((2 <= a_id845) & (q_id844 = (a_id845 * b_id846))) \<longrightarrow> (q_id844 <= a_id845))))) & (\<exists> k_id847::int. ((1 <= k_id847) & (x_id838 = (q_id844 * k_id847))))) \<longrightarrow> (In q_id844 ps_id839)))))))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> x_id848::int. (((1 <= x_id848) & (x_id848 <= n)) \<longrightarrow> (((0 <= (Znth x_id848 counts 0)) & ((Znth x_id848 counts 0) <= ((p + 1) - 2))) & (\<exists> ps_id849::(int list). (((((Zlength ps_id849) = (Znth x_id848 counts 0)) & (NoDup ps_id849)) & (\<forall> q_id850::int. ((In q_id850 ps_id849) \<longrightarrow> ((((2 <= q_id850) & (q_id850 < (p + 1))) & (\<forall> a_id851::int. (\<forall> b_id852::int. (((2 <= a_id851) & (q_id850 = (a_id851 * b_id852))) \<longrightarrow> (q_id850 <= a_id851))))) & (\<exists> k_id853::int. ((1 <= k_id853) & (x_id848 = (q_id850 * k_id853)))))))) & (\<forall> q_id854::int. (((((2 <= q_id854) & (q_id854 < (p + 1))) & (\<forall> a_id855::int. (\<forall> b_id856::int. (((2 <= a_id855) & (q_id854 = (a_id855 * b_id856))) \<longrightarrow> (q_id854 <= a_id855))))) & (\<exists> k_id857::int. ((1 <= k_id857) & (x_id848 = (q_id854 * k_id857))))) \<longrightarrow> (In q_id854 ps_id849))))))))\<rceil>\<^sub>p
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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id864::int. (((((2 <= q_id864) & (q_id864 < p)) & (\<forall> a_id865::int. (\<forall> b_id866::int. (((2 <= a_id865) & (q_id864 = (a_id865 * b_id866))) \<longrightarrow> (q_id864 <= a_id865))))) & (\<exists> k_id867::int. ((1 <= k_id867) & (x = (q_id864 * k_id867))))) \<longrightarrow> (In q_id864 ps)))))))) \<longrightarrow>
      (\<forall> x_id868::int. (((1 <= x_id868) & (x_id868 <= n)) \<longrightarrow> (((0 <= (Znth x_id868 counts 0)) & ((Znth x_id868 counts 0) <= ((p + 1) - 2))) & (\<exists> ps_id869::(int list). (((((Zlength ps_id869) = (Znth x_id868 counts 0)) & (NoDup ps_id869)) & (\<forall> q_id870::int. ((In q_id870 ps_id869) \<longrightarrow> ((((2 <= q_id870) & (q_id870 < (p + 1))) & (\<forall> a_id871::int. (\<forall> b_id872::int. (((2 <= a_id871) & (q_id870 = (a_id871 * b_id872))) \<longrightarrow> (q_id870 <= a_id871))))) & (\<exists> k_id873::int. ((1 <= k_id873) & (x_id868 = (q_id870 * k_id873)))))))) & (\<forall> q_id874::int. (((((2 <= q_id874) & (q_id874 < (p + 1))) & (\<forall> a_id875::int. (\<forall> b_id876::int. (((2 <= a_id875) & (q_id874 = (a_id875 * b_id876))) \<longrightarrow> (q_id874 <= a_id875))))) & (\<exists> k_id877::int. ((1 <= k_id877) & (x_id868 = (q_id874 * k_id877))))) \<longrightarrow> (In q_id874 ps_id869))))))))))"

abbreviation solver_entail_wit_6 :: "bool" where
  "solver_entail_wit_6 \<equiv>
    (
(\<forall> (n::int) (counts::(int list)).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (n - 1))) & ((((Znth x counts 0) = 2) & (AlmostPrime x)) | (((Znth x counts 0) ~= 2) & ~((AlmostPrime x))))))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)) |-- (  EX counts_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= (1 - 1))\<rceil>\<^sub>p &&
  \<lceil>(Spec ((1::int) - 1) (0::int))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id879::int. (((1 <= x_id879) & (x_id879 <= n)) \<longrightarrow> (((0 <= (Znth x_id879 counts_2 0)) & ((Znth x_id879 counts_2 0) <= (n - 1))) & ((((Znth x_id879 counts_2 0) = 2) & (AlmostPrime x_id879)) | (((Znth x_id879 counts_2 0) ~= 2) & ~((AlmostPrime x_id879)))))))\<rceil>\<^sub>p
  &&  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts_2)))))) \<or>
(
(\<forall> (n::int) (counts::(int list)).
      ((1 <= n) \<longrightarrow>
      (n <= 3000) \<longrightarrow>
      ((Zlength counts) = 3005) \<longrightarrow>
      (\<forall> x_id880::int. (((1 <= x_id880) & (x_id880 <= n)) \<longrightarrow> (((0 <= (Znth x_id880 counts 0)) & ((Znth x_id880 counts 0) <= (n - 1))) & ((((Znth x_id880 counts 0) = 2) & (AlmostPrime x_id880)) | (((Znth x_id880 counts 0) ~= 2) & ~((AlmostPrime x_id880))))))) \<longrightarrow>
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
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)) |-- (  EX counts_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (v + 1))\<rceil>\<^sub>p &&
  \<lceil>((v + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (cnt + 1))\<rceil>\<^sub>p &&
  \<lceil>((cnt + 1) <= ((v + 1) - 1))\<rceil>\<^sub>p &&
  \<lceil>(Spec ((v + 1) - 1) (cnt + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id883::int. (((1 <= x_id883) & (x_id883 <= n)) \<longrightarrow> (((0 <= (Znth x_id883 counts_2 0)) & ((Znth x_id883 counts_2 0) <= (n - 1))) & ((((Znth x_id883 counts_2 0) = 2) & (AlmostPrime x_id883)) | (((Znth x_id883 counts_2 0) ~= 2) & ~((AlmostPrime x_id883)))))))\<rceil>\<^sub>p
  &&  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts_2)))))) \<or>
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
      (\<forall> x_id884::int. (((1 <= x_id884) & (x_id884 <= n)) \<longrightarrow> (((0 <= (Znth x_id884 counts 0)) & ((Znth x_id884 counts 0) <= (n - 1))) & ((((Znth x_id884 counts 0) = 2) & (AlmostPrime x_id884)) | (((Znth x_id884 counts 0) ~= 2) & ~((AlmostPrime x_id884))))))) \<longrightarrow>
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
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)) |-- (  EX counts_2::(int list).
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (v + 1))\<rceil>\<^sub>p &&
  \<lceil>((v + 1) <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= cnt)\<rceil>\<^sub>p &&
  \<lceil>(cnt <= ((v + 1) - 1))\<rceil>\<^sub>p &&
  \<lceil>(Spec ((v + 1) - 1) cnt)\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts_2) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id887::int. (((1 <= x_id887) & (x_id887 <= n)) \<longrightarrow> (((0 <= (Znth x_id887 counts_2 0)) & ((Znth x_id887 counts_2 0) <= (n - 1))) & ((((Znth x_id887 counts_2 0) = 2) & (AlmostPrime x_id887)) | (((Znth x_id887 counts_2 0) ~= 2) & ~((AlmostPrime x_id887)))))))\<rceil>\<^sub>p
  &&  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts_2)))))) \<or>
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
      (\<forall> x_id888::int. (((1 <= x_id888) & (x_id888 <= n)) \<longrightarrow> (((0 <= (Znth x_id888 counts 0)) & ((Znth x_id888 counts 0) <= (n - 1))) & ((((Znth x_id888 counts 0) = 2) & (AlmostPrime x_id888)) | (((Znth x_id888 counts 0) ~= 2) & ~((AlmostPrime x_id888))))))) \<longrightarrow>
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
      (\<forall> x_id891::int. (((1 <= x_id891) & (x_id891 <= n)) \<longrightarrow> (((0 <= (Znth x_id891 counts 0)) & ((Znth x_id891 counts 0) <= (n - 1))) & ((((Znth x_id891 counts 0) = 2) & (AlmostPrime x_id891)) | (((Znth x_id891 counts 0) ~= 2) & ~((AlmostPrime x_id891))))))) \<longrightarrow>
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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 2))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (q < p)) & (\<forall> a::int. (\<forall> b::int. (((2 <= a) & (q = (a * b))) \<longrightarrow> (q <= a))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k)))))))) & (\<forall> q_id899::int. (((((2 <= q_id899) & (q_id899 < p)) & (\<forall> a_id900::int. (\<forall> b_id901::int. (((2 <= a_id900) & (q_id899 = (a_id900 * b_id901))) \<longrightarrow> (q_id899 <= a_id900))))) & (\<exists> k_id902::int. ((1 <= k_id902) & (x = (q_id899 * k_id902))))) \<longrightarrow> (In q_id899 ps)))))))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)) |-- (  \<lceil>(p <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id903::int. (((1 <= x_id903) & (x_id903 <= n)) \<longrightarrow> (((0 <= (Znth x_id903 counts 0)) & ((Znth x_id903 counts 0) <= (p - 2))) & (\<exists> ps_id904::(int list). (((((Zlength ps_id904) = (Znth x_id903 counts 0)) & (NoDup ps_id904)) & (\<forall> q_id905::int. ((In q_id905 ps_id904) \<longrightarrow> ((((2 <= q_id905) & (q_id905 < p)) & (\<forall> a_id906::int. (\<forall> b_id907::int. (((2 <= a_id906) & (q_id905 = (a_id906 * b_id907))) \<longrightarrow> (q_id905 <= a_id906))))) & (\<exists> k_id908::int. ((1 <= k_id908) & (x_id903 = (q_id905 * k_id908)))))))) & (\<forall> q_id909::int. (((((2 <= q_id909) & (q_id909 < p)) & (\<forall> a_id910::int. (\<forall> b_id911::int. (((2 <= a_id910) & (q_id909 = (a_id910 * b_id911))) \<longrightarrow> (q_id909 <= a_id910))))) & (\<exists> k_id912::int. ((1 <= k_id912) & (x_id903 = (q_id909 * k_id912))))) \<longrightarrow> (In q_id909 ps_id904))))))))\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''ndiv'') + (p * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth p counts 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''ndiv'') p (0::int) (3005::int) counts)))))"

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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id918::int. (\<forall> b_id919::int. (((2 <= a_id918) & (q = (a_id918 * b_id919))) \<longrightarrow> (q <= a_id918))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id921::int. (((((2 <= q_id921) & (\<forall> a_id922::int. (\<forall> b_id923::int. (((2 <= a_id922) & (q_id921 = (a_id922 * b_id923))) \<longrightarrow> (q_id921 <= a_id922))))) & (\<exists> k_id924::int. ((1 <= k_id924) & (x = (q_id921 * k_id924))))) & ((q_id921 < p) | ((q_id921 = p) & (x < m)))) \<longrightarrow> (In q_id921 ps)))))))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)) |-- (  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> a_id925::int. (\<forall> b_id926::int. (((2 <= a_id925) & (p = (a_id925 * b_id926))) \<longrightarrow> (p <= a_id925))))\<rceil>\<^sub>p &&
  \<lceil>(p <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= (n + p))\<rceil>\<^sub>p &&
  \<lceil>(1 <= t)\<rceil>\<^sub>p &&
  \<lceil>(m = (p * t))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id927::int. (((1 <= x_id927) & (x_id927 <= n)) \<longrightarrow> (((0 <= (Znth x_id927 counts 0)) & ((Znth x_id927 counts 0) <= (p - 1))) & (\<exists> ps_id928::(int list). (((((Zlength ps_id928) = (Znth x_id927 counts 0)) & (NoDup ps_id928)) & (\<forall> q_id929::int. ((In q_id929 ps_id928) \<longrightarrow> ((((2 <= q_id929) & (\<forall> a_id930::int. (\<forall> b_id931::int. (((2 <= a_id930) & (q_id929 = (a_id930 * b_id931))) \<longrightarrow> (q_id929 <= a_id930))))) & (\<exists> k_id932::int. ((1 <= k_id932) & (x_id927 = (q_id929 * k_id932))))) & ((q_id929 < p) | ((q_id929 = p) & (x_id927 < m))))))) & (\<forall> q_id933::int. (((((2 <= q_id933) & (\<forall> a_id934::int. (\<forall> b_id935::int. (((2 <= a_id934) & (q_id933 = (a_id934 * b_id935))) \<longrightarrow> (q_id933 <= a_id934))))) & (\<exists> k_id936::int. ((1 <= k_id936) & (x_id927 = (q_id933 * k_id936))))) & ((q_id933 < p) | ((q_id933 = p) & (x_id927 < m)))) \<longrightarrow> (In q_id933 ps_id928))))))))\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''ndiv'') + (m * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth m counts 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''ndiv'') m (0::int) (3005::int) counts)))))"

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
      (\<forall> x::int. (((1 <= x) & (x <= n)) \<longrightarrow> (((0 <= (Znth x counts 0)) & ((Znth x counts 0) <= (p - 1))) & (\<exists> ps::(int list). (((((Zlength ps) = (Znth x counts 0)) & (NoDup ps)) & (\<forall> q::int. ((In q ps) \<longrightarrow> ((((2 <= q) & (\<forall> a_id942::int. (\<forall> b_id943::int. (((2 <= a_id942) & (q = (a_id942 * b_id943))) \<longrightarrow> (q <= a_id942))))) & (\<exists> k::int. ((1 <= k) & (x = (q * k))))) & ((q < p) | ((q = p) & (x < m))))))) & (\<forall> q_id945::int. (((((2 <= q_id945) & (\<forall> a_id946::int. (\<forall> b_id947::int. (((2 <= a_id946) & (q_id945 = (a_id946 * b_id947))) \<longrightarrow> (q_id945 <= a_id946))))) & (\<exists> k_id948::int. ((1 <= k_id948) & (x = (q_id945 * k_id948))))) & ((q_id945 < p) | ((q_id945 = p) & (x < m)))) \<longrightarrow> (In q_id945 ps)))))))) \<longrightarrow>
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)) |-- (  \<lceil>(m <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(2 <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> a_id949::int. (\<forall> b_id950::int. (((2 <= a_id949) & (p = (a_id949 * b_id950))) \<longrightarrow> (p <= a_id949))))\<rceil>\<^sub>p &&
  \<lceil>(p <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= (n + p))\<rceil>\<^sub>p &&
  \<lceil>(1 <= t)\<rceil>\<^sub>p &&
  \<lceil>(m = (p * t))\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id951::int. (((1 <= x_id951) & (x_id951 <= n)) \<longrightarrow> (((0 <= (Znth x_id951 counts 0)) & ((Znth x_id951 counts 0) <= (p - 1))) & (\<exists> ps_id952::(int list). (((((Zlength ps_id952) = (Znth x_id951 counts 0)) & (NoDup ps_id952)) & (\<forall> q_id953::int. ((In q_id953 ps_id952) \<longrightarrow> ((((2 <= q_id953) & (\<forall> a_id954::int. (\<forall> b_id955::int. (((2 <= a_id954) & (q_id953 = (a_id954 * b_id955))) \<longrightarrow> (q_id953 <= a_id954))))) & (\<exists> k_id956::int. ((1 <= k_id956) & (x_id951 = (q_id953 * k_id956))))) & ((q_id953 < p) | ((q_id953 = p) & (x_id951 < m))))))) & (\<forall> q_id957::int. (((((2 <= q_id957) & (\<forall> a_id958::int. (\<forall> b_id959::int. (((2 <= a_id958) & (q_id957 = (a_id958 * b_id959))) \<longrightarrow> (q_id957 <= a_id958))))) & (\<exists> k_id960::int. ((1 <= k_id960) & (x_id951 = (q_id957 * k_id960))))) & ((q_id957 < p) | ((q_id957 = p) & (x_id951 < m)))) \<longrightarrow> (In q_id957 ps_id952))))))))\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''ndiv'') + (m * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |->_)
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''ndiv'') m (0::int) (3005::int) counts)))))"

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
      ((  (IntArray.full (cenv_variable_address qcp_selected_env ''ndiv'') (3005::int) counts)) |-- (  \<lceil>(v <= n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 3000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= v)\<rceil>\<^sub>p &&
  \<lceil>(v <= (n + 1))\<rceil>\<^sub>p &&
  \<lceil>(0 <= cnt)\<rceil>\<^sub>p &&
  \<lceil>(cnt <= (v - 1))\<rceil>\<^sub>p &&
  \<lceil>(Spec (v - 1) cnt)\<rceil>\<^sub>p &&
  \<lceil>((Zlength counts) = 3005)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> x_id962::int. (((1 <= x_id962) & (x_id962 <= n)) \<longrightarrow> (((0 <= (Znth x_id962 counts 0)) & ((Znth x_id962 counts 0) <= (n - 1))) & ((((Znth x_id962 counts 0) = 2) & (AlmostPrime x_id962)) | (((Znth x_id962 counts 0) ~= 2) & ~((AlmostPrime x_id962)))))))\<rceil>\<^sub>p
  &&  (((cenv_variable_address qcp_selected_env ''ndiv'') + (v * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth v counts 0))
  ** (IntArray.missing_i (cenv_variable_address qcp_selected_env ''ndiv'') v (0::int) (3005::int) counts)))))"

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
