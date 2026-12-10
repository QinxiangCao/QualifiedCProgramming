theory P011_460A_vasya_and_socks_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P011_460A_vasya_and_socks_lib"
begin

named_theorems P011_460A_vasya_and_socks_goal_vc_proofs "Primary VC proofs"

locale P011_460A_vasya_and_socks_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (n::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      ((  (&(''days'') # INT |->_)
  ** (&(''n'') # INT |-> n)
  ** (&(''m'') # INT |-> m)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  (&(''m'') # INT |-> m)
  ** (&(''days'') # INT |-> days)
  ** (&(''n'') # INT |-> n_2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  (&(''m'') # INT |-> m)
  ** (&(''days'') # INT |-> days)
  ** (&(''n'') # INT |-> n_2)) |-- (  \<lceil>((days + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (days + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  (&(''m'') # INT |-> m)
  ** (&(''days'') # INT |-> days)
  ** (&(''n'') # INT |-> n_2)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  (&(''m'') # INT |-> m)
  ** (&(''days'') # INT |-> (days + 1))
  ** (&(''n'') # INT |-> n_2)) |-- (  \<lceil>((n_2 - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (n_2 - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  (&(''m'') # INT |-> m)
  ** (&(''days'') # INT |-> (days + 1))
  ** (&(''n'') # INT |-> n_2)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  (&(''m'') # INT |-> m)
  ** (&(''days'') # INT |-> (days + 1))
  ** (&(''n'') # INT |-> (n_2 - 1))) |-- (  \<lceil>(((days + 1) ~= (INT_MIN)) | (m ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(m ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  (&(''m'') # INT |-> m)
  ** (&(''days'') # INT |-> (days + 1))
  ** (&(''n'') # INT |-> (n_2 - 1))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) = 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  (&(''m'') # INT |-> m)
  ** (&(''days'') # INT |-> (days + 1))
  ** (&(''n'') # INT |-> (n_2 - 1))) |-- (  \<lceil>(((n_2 - 1) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((n_2 - 1) + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) = 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  (&(''m'') # INT |-> m)
  ** (&(''days'') # INT |-> (days + 1))
  ** (&(''n'') # INT |-> (n_2 - 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (n::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(2 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 100)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 200)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(n = ((n + (0 \<div> m)) - 0))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> d::int. (((1 <= d) & (d <= 0)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0)))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (n::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> d_id404::int. (((1 <= d_id404) & (d_id404 <= 0)) \<longrightarrow> (((n + ((d_id404 - 1) \<div> m)) - (d_id404 - 1)) > 0)))\<rceil>\<^sub>p &&
  \<lceil>(n = ((n + (0 \<div> m)) - 0))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= 0)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0)))))"

abbreviation solver_entail_wit_1_split_goal_2 :: "bool" where
  "solver_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (n::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (n = ((n + (0 \<div> m)) - 0))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) = 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(2 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (days + 1))\<rceil>\<^sub>p &&
  \<lceil>((days + 1) <= 200)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((n_2 - 1) + 1))\<rceil>\<^sub>p &&
  \<lceil>(((n_2 - 1) + 1) <= 100)\<rceil>\<^sub>p &&
  \<lceil>(((n_2 - 1) + 1) = ((n + ((days + 1) \<div> m)) - (days + 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> d_id407::int. (((1 <= d_id407) & (d_id407 <= (days + 1))) \<longrightarrow> (((n + ((d_id407 - 1) \<div> m)) - (d_id407 - 1)) > 0)))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) = 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d_id408::int. (((1 <= d_id408) & (d_id408 <= days)) \<longrightarrow> (((n + ((d_id408 - 1) \<div> m)) - (d_id408 - 1)) > 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> d_id409::int. (((1 <= d_id409) & (d_id409 <= (days + 1))) \<longrightarrow> (((n + ((d_id409 - 1) \<div> m)) - (d_id409 - 1)) > 0)))\<rceil>\<^sub>p &&
  \<lceil>(((((n + (days \<div> m)) - days) - 1) + 1) = ((n + ((days + 1) \<div> m)) - (days + 1)))\<rceil>\<^sub>p &&
  \<lceil>((days + 1) <= 200)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_1_split_goal_1 :: "bool" where
  "solver_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) = 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      (\<forall> d_id411::int. (((1 <= d_id411) & (d_id411 <= (days + 1))) \<longrightarrow> (((n + ((d_id411 - 1) \<div> m)) - (d_id411 - 1)) > 0)))))"

abbreviation solver_entail_wit_2_1_split_goal_2 :: "bool" where
  "solver_entail_wit_2_1_split_goal_2 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) = 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      (((((n + (days \<div> m)) - days) - 1) + 1) = ((n + ((days + 1) \<div> m)) - (days + 1)))))"

abbreviation solver_entail_wit_2_1_split_goal_3 :: "bool" where
  "solver_entail_wit_2_1_split_goal_3 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) = 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((days + 1) <= 200)))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) ~= 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100)\<rceil>\<^sub>p &&
  \<lceil>(2 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 100)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (days + 1))\<rceil>\<^sub>p &&
  \<lceil>((days + 1) <= 200)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (n_2 - 1))\<rceil>\<^sub>p &&
  \<lceil>((n_2 - 1) <= 100)\<rceil>\<^sub>p &&
  \<lceil>((n_2 - 1) = ((n + ((days + 1) \<div> m)) - (days + 1)))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> d_id415::int. (((1 <= d_id415) & (d_id415 <= (days + 1))) \<longrightarrow> (((n + ((d_id415 - 1) \<div> m)) - (d_id415 - 1)) > 0)))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) ~= 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d_id416::int. (((1 <= d_id416) & (d_id416 <= days)) \<longrightarrow> (((n + ((d_id416 - 1) \<div> m)) - (d_id416 - 1)) > 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> d_id417::int. (((1 <= d_id417) & (d_id417 <= (days + 1))) \<longrightarrow> (((n + ((d_id417 - 1) \<div> m)) - (d_id417 - 1)) > 0)))\<rceil>\<^sub>p &&
  \<lceil>((((n + (days \<div> m)) - days) - 1) = ((n + ((days + 1) \<div> m)) - (days + 1)))\<rceil>\<^sub>p &&
  \<lceil>((days + 1) <= 200)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) ~= 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      (\<forall> d_id419::int. (((1 <= d_id419) & (d_id419 <= (days + 1))) \<longrightarrow> (((n + ((d_id419 - 1) \<div> m)) - (d_id419 - 1)) > 0)))))"

abbreviation solver_entail_wit_2_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_2_split_goal_2 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) ~= 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((((n + (days \<div> m)) - days) - 1) = ((n + ((days + 1) \<div> m)) - (days + 1)))))"

abbreviation solver_entail_wit_2_2_split_goal_3 :: "bool" where
  "solver_entail_wit_2_2_split_goal_3 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((((days + 1) % m) ~= 0) \<longrightarrow>
      (n_2 > 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((days + 1) <= 200)))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 <= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec n m days)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 <= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d_id423::int. (((1 <= d_id423) & (d_id423 <= days)) \<longrightarrow> (((n + ((d_id423 - 1) \<div> m)) - (d_id423 - 1)) > 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec n m days)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (m::int) (days::int) (n_2::int).
      ((n_2 <= 0) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100) \<longrightarrow>
      (2 <= m) \<longrightarrow>
      (m <= 100) \<longrightarrow>
      (0 <= days) \<longrightarrow>
      (days <= 200) \<longrightarrow>
      (0 <= n_2) \<longrightarrow>
      (n_2 <= 100) \<longrightarrow>
      (n_2 = ((n + (days \<div> m)) - days)) \<longrightarrow>
      (\<forall> d::int. (((1 <= d) & (d <= days)) \<longrightarrow> (((n + ((d - 1) \<div> m)) - (d - 1)) > 0))) \<longrightarrow>
      (Spec n m days)))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Spec"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P011_460A_vasya_and_socks_goal_Operations 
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
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"

end
