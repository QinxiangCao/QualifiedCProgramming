theory P018_1382B_sequential_nim_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P018_1382B_sequential_nim_lib"
begin

named_theorems P018_1382B_sequential_nim_goal_vc_proofs "Primary VC proofs"

locale P018_1382B_sequential_nim_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (piles::(int list)) (a::int) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i piles 0)) & ((Znth i piles 0) <= 1000000000)))) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''c'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (IntArray.full a n piles)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      ((c < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i piles 0)) & ((Znth i piles 0) <= 1000000000)))) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (\<forall> i_id460::int. (((0 <= i_id460) & (i_id460 < c)) \<longrightarrow> ((Znth i_id460 piles 0) = 1))) \<longrightarrow>
      ((  (IntArray.full a n piles)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      (((Znth c piles 0) = 1) \<longrightarrow>
      (c < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i piles 0)) & ((Znth i piles 0) <= 1000000000)))) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (\<forall> i_id462::int. (((0 <= i_id462) & (i_id462 < c)) \<longrightarrow> ((Znth i_id462 piles 0) = 1))) \<longrightarrow>
      ((  (IntArray.full a n piles)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>((c + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (c + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      (((Znth c piles 0) = 1) \<longrightarrow>
      (c < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i piles 0)) & ((Znth i piles 0) <= 1000000000)))) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (\<forall> i_id464::int. (((0 <= i_id464) & (i_id464 < c)) \<longrightarrow> ((Znth i_id464 piles 0) = 1))) \<longrightarrow>
      ((  (IntArray.full a n piles)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      ((c = n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (LeadingOnes piles c) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** (IntArray.full a n piles)) |-- (  \<lceil>((n ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      ((c = n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (LeadingOnes piles c) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** (IntArray.full a n piles)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      ((c = n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (LeadingOnes piles c) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** (IntArray.full a n piles)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      ((c ~= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (LeadingOnes piles c) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** (IntArray.full a n piles)) |-- (  \<lceil>((c ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      ((c ~= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (LeadingOnes piles c) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** (IntArray.full a n piles)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      ((c ~= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (LeadingOnes piles c) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** (IntArray.full a n piles)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (piles::(int list)) (a::int) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i piles 0)) & ((Znth i piles 0) <= 1000000000)))) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      ((  (IntArray.full a n piles)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength piles))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id466::int. (((0 <= i_id466) & (i_id466 < n)) \<longrightarrow> ((1 <= (Znth i_id466 piles 0)) & ((Znth i_id466 piles 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id467::int. (((0 <= i_id467) & (i_id467 < 0)) \<longrightarrow> ((Znth i_id467 piles 0) = 1)))\<rceil>\<^sub>p
  &&  (IntArray.full a n piles)))))) \<or>
(
(\<forall> (piles::(int list)) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i_id468::int. (((0 <= i_id468) & (i_id468 < n)) \<longrightarrow> ((1 <= (Znth i_id468 piles 0)) & ((Znth i_id468 piles 0) <= 1000000000)))) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> i_id469::int. (((0 <= i_id469) & (i_id469 < 0)) \<longrightarrow> ((Znth i_id469 piles 0) = 1)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (piles::(int list)) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i piles 0)) & ((Znth i piles 0) <= 1000000000)))) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (\<forall> i_id471::int. (((0 <= i_id471) & (i_id471 < 0)) \<longrightarrow> ((Znth i_id471 piles 0) = 1)))))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      (((Znth c piles 0) = 1) \<longrightarrow>
      (c < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i piles 0)) & ((Znth i piles 0) <= 1000000000)))) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (\<forall> i_id473::int. (((0 <= i_id473) & (i_id473 < c)) \<longrightarrow> ((Znth i_id473 piles 0) = 1))) \<longrightarrow>
      ((  (IntArray.full a n piles)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength piles))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id474::int. (((0 <= i_id474) & (i_id474 < n)) \<longrightarrow> ((1 <= (Znth i_id474 piles 0)) & ((Znth i_id474 piles 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (c + 1))\<rceil>\<^sub>p &&
  \<lceil>((c + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id475::int. (((0 <= i_id475) & (i_id475 < (c + 1))) \<longrightarrow> ((Znth i_id475 piles 0) = 1)))\<rceil>\<^sub>p
  &&  (IntArray.full a n piles)))))"

abbreviation solver_entail_wit_3_1 :: "bool" where
  "solver_entail_wit_3_1 \<equiv>
    (
(\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      ((c >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i piles 0)) & ((Znth i piles 0) <= 1000000000)))) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (\<forall> i_id477::int. (((0 <= i_id477) & (i_id477 < c)) \<longrightarrow> ((Znth i_id477 piles 0) = 1))) \<longrightarrow>
      ((  (IntArray.full a n piles)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength piles))\<rceil>\<^sub>p &&
  \<lceil>(0 <= c)\<rceil>\<^sub>p &&
  \<lceil>(c <= n)\<rceil>\<^sub>p &&
  \<lceil>(LeadingOnes piles c)\<rceil>\<^sub>p
  &&  (IntArray.full a n piles)))))) \<or>
(
(\<forall> (piles::(int list)) (n::int) (c::int).
      ((c >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (\<forall> i_id478::int. (((0 <= i_id478) & (i_id478 < n)) \<longrightarrow> ((1 <= (Znth i_id478 piles 0)) & ((Znth i_id478 piles 0) <= 1000000000)))) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (\<forall> i_id479::int. (((0 <= i_id479) & (i_id479 < c)) \<longrightarrow> ((Znth i_id479 piles 0) = 1))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(LeadingOnes piles c)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_3_1_split_goal_1 :: "bool" where
  "solver_entail_wit_3_1_split_goal_1 \<equiv>
    (\<forall> (piles::(int list)) (n::int) (c::int).
      ((c >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i piles 0)) & ((Znth i piles 0) <= 1000000000)))) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (\<forall> i_id481::int. (((0 <= i_id481) & (i_id481 < c)) \<longrightarrow> ((Znth i_id481 piles 0) = 1))) \<longrightarrow>
      (LeadingOnes piles c)))"

abbreviation solver_entail_wit_3_2 :: "bool" where
  "solver_entail_wit_3_2 \<equiv>
    (
(\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      (((Znth c piles 0) ~= 1) \<longrightarrow>
      (c < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i piles 0)) & ((Znth i piles 0) <= 1000000000)))) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (\<forall> i_id483::int. (((0 <= i_id483) & (i_id483 < c)) \<longrightarrow> ((Znth i_id483 piles 0) = 1))) \<longrightarrow>
      ((  (IntArray.full a n piles)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength piles))\<rceil>\<^sub>p &&
  \<lceil>(0 <= c)\<rceil>\<^sub>p &&
  \<lceil>(c <= n)\<rceil>\<^sub>p &&
  \<lceil>(LeadingOnes piles c)\<rceil>\<^sub>p
  &&  (IntArray.full a n piles)))))) \<or>
(
(\<forall> (piles::(int list)) (n::int) (c::int).
      (((Znth c piles 0) ~= 1) \<longrightarrow>
      (c < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (\<forall> i_id484::int. (((0 <= i_id484) & (i_id484 < n)) \<longrightarrow> ((1 <= (Znth i_id484 piles 0)) & ((Znth i_id484 piles 0) <= 1000000000)))) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (\<forall> i_id485::int. (((0 <= i_id485) & (i_id485 < c)) \<longrightarrow> ((Znth i_id485 piles 0) = 1))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(LeadingOnes piles c)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_3_2_split_goal_1 :: "bool" where
  "solver_entail_wit_3_2_split_goal_1 \<equiv>
    (\<forall> (piles::(int list)) (n::int) (c::int).
      (((Znth c piles 0) ~= 1) \<longrightarrow>
      (c < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i piles 0)) & ((Znth i piles 0) <= 1000000000)))) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (\<forall> i_id487::int. (((0 <= i_id487) & (i_id487 < c)) \<longrightarrow> ((Znth i_id487 piles 0) = 1))) \<longrightarrow>
      (LeadingOnes piles c)))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      (((c % 2) ~= 0) \<longrightarrow>
      (c ~= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (LeadingOnes piles c) \<longrightarrow>
      ((  (IntArray.full a n piles)) |-- (  EX out::int.
  \<lceil>(Spec piles out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full a n piles)))))) \<or>
(
(\<forall> (piles::(int list)) (n::int) (c::int).
      (((c % 2) ~= 0) \<longrightarrow>
      (c ~= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (LeadingOnes piles c) \<longrightarrow>
      ((  TT && emp ) |-- (  EX out::int.
  \<lceil>(Spec piles out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      (((c % 2) = 0) \<longrightarrow>
      (c ~= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (LeadingOnes piles c) \<longrightarrow>
      ((  (IntArray.full a n piles)) |-- (  EX out::int.
  \<lceil>(Spec piles out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (1::int))\<rceil>\<^sub>p
  &&  (IntArray.full a n piles)))))) \<or>
(
(\<forall> (piles::(int list)) (n::int) (c::int).
      (((c % 2) = 0) \<longrightarrow>
      (c ~= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (LeadingOnes piles c) \<longrightarrow>
      ((  TT && emp ) |-- (  EX out::int.
  \<lceil>(Spec piles out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_3 :: "bool" where
  "solver_return_wit_3 \<equiv>
    (
(\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      (((n % 2) ~= 1) \<longrightarrow>
      (c = n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (LeadingOnes piles c) \<longrightarrow>
      ((  (IntArray.full a n piles)) |-- (  EX out::int.
  \<lceil>(Spec piles out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (0::int))\<rceil>\<^sub>p
  &&  (IntArray.full a n piles)))))) \<or>
(
(\<forall> (piles::(int list)) (n::int) (c::int).
      (((n % 2) ~= 1) \<longrightarrow>
      (c = n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (LeadingOnes piles c) \<longrightarrow>
      ((  TT && emp ) |-- (  EX out::int.
  \<lceil>(Spec piles out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_4 :: "bool" where
  "solver_return_wit_4 \<equiv>
    (
(\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      (((n % 2) = 1) \<longrightarrow>
      (c = n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (LeadingOnes piles c) \<longrightarrow>
      ((  (IntArray.full a n piles)) |-- (  EX out::int.
  \<lceil>(Spec piles out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (1::int))\<rceil>\<^sub>p
  &&  (IntArray.full a n piles)))))) \<or>
(
(\<forall> (piles::(int list)) (n::int) (c::int).
      (((n % 2) = 1) \<longrightarrow>
      (c = n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (LeadingOnes piles c) \<longrightarrow>
      ((  TT && emp ) |-- (  EX out::int.
  \<lceil>(Spec piles out)\<rceil>\<^sub>p &&
  \<lceil>(SolverReturnBridge out (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (piles::(int list)) (a::int) (n::int) (c::int).
      ((c < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i piles 0)) & ((Znth i piles 0) <= 1000000000)))) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (\<forall> i_id489::int. (((0 <= i_id489) & (i_id489 < c)) \<longrightarrow> ((Znth i_id489 piles 0) = 1))) \<longrightarrow>
      ((  (IntArray.full a n piles)) |-- (  \<lceil>(c < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength piles))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id490::int. (((0 <= i_id490) & (i_id490 < n)) \<longrightarrow> ((1 <= (Znth i_id490 piles 0)) & ((Znth i_id490 piles 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= c)\<rceil>\<^sub>p &&
  \<lceil>(c <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id491::int. (((0 <= i_id491) & (i_id491 < c)) \<longrightarrow> ((Znth i_id491 piles 0) = 1)))\<rceil>\<^sub>p
  &&  ((a + (c * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth c piles 0))
  ** (IntArray.missing_i a c (0::int) n piles)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["IntArray.missing_i", "SolverReturnBridge", "Spec", "LeadingOnes", "IntArray.full", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P018_1382B_sequential_nim_goal_Operations 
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
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_entail_wit_3_1: "solver_entail_wit_3_1"
  and proof_of_solver_entail_wit_3_2: "solver_entail_wit_3_2"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_return_wit_3: "solver_return_wit_3"
  and proof_of_solver_return_wit_4: "solver_return_wit_4"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"

end
