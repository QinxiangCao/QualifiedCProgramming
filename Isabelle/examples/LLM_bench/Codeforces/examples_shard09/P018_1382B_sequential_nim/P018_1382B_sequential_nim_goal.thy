theory P018_1382B_sequential_nim_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P018_1382B_sequential_nim_lib"
begin

named_theorems P018_1382B_sequential_nim_goal_vc_proofs "Primary VC proofs"

locale P018_1382B_sequential_nim_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (piles::(int list)) (a::int) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i piles 0)) & ((Znth i piles 0) <= 1000000000)))) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      ((  (&(''c'') # INT |->_)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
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
      (\<forall> i_id411::int. (((0 <= i_id411) & (i_id411 < c)) \<longrightarrow> ((Znth i_id411 piles 0) = 1))) \<longrightarrow>
      ((  (IntArray.full a n piles)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''c'') # INT |-> c)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id413::int. (((0 <= i_id413) & (i_id413 < c)) \<longrightarrow> ((Znth i_id413 piles 0) = 1))) \<longrightarrow>
      ((  (IntArray.full a n piles)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''c'') # INT |-> c)) |-- (  \<lceil>((c + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id415::int. (((0 <= i_id415) & (i_id415 < c)) \<longrightarrow> ((Znth i_id415 piles 0) = 1))) \<longrightarrow>
      ((  (IntArray.full a n piles)
  ** (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''c'') # INT |-> c)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''c'') # INT |-> c)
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
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''c'') # INT |-> c)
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
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''c'') # INT |-> c)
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
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''c'') # INT |-> c)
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
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''c'') # INT |-> c)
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
      ((  (&(''a'') # PTR |-> a)
  ** (&(''n'') # INT |-> n)
  ** (&(''c'') # INT |-> c)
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
  \<lceil>(\<forall> i_id417::int. (((0 <= i_id417) & (i_id417 < n)) \<longrightarrow> ((1 <= (Znth i_id417 piles 0)) & ((Znth i_id417 piles 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id418::int. (((0 <= i_id418) & (i_id418 < 0)) \<longrightarrow> ((Znth i_id418 piles 0) = 1)))\<rceil>\<^sub>p
  &&  (IntArray.full a n piles)))))) \<or>
(
(\<forall> (piles::(int list)) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i_id419::int. (((0 <= i_id419) & (i_id419 < n)) \<longrightarrow> ((1 <= (Znth i_id419 piles 0)) & ((Znth i_id419 piles 0) <= 1000000000)))) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> i_id420::int. (((0 <= i_id420) & (i_id420 < 0)) \<longrightarrow> ((Znth i_id420 piles 0) = 1)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (piles::(int list)) (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((1 <= (Znth i piles 0)) & ((Znth i piles 0) <= 1000000000)))) \<longrightarrow>
      (n = (Zlength piles)) \<longrightarrow>
      (\<forall> i_id422::int. (((0 <= i_id422) & (i_id422 < 0)) \<longrightarrow> ((Znth i_id422 piles 0) = 1)))))"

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
      (\<forall> i_id424::int. (((0 <= i_id424) & (i_id424 < c)) \<longrightarrow> ((Znth i_id424 piles 0) = 1))) \<longrightarrow>
      ((  (IntArray.full a n piles)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength piles))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id425::int. (((0 <= i_id425) & (i_id425 < n)) \<longrightarrow> ((1 <= (Znth i_id425 piles 0)) & ((Znth i_id425 piles 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (c + 1))\<rceil>\<^sub>p &&
  \<lceil>((c + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id426::int. (((0 <= i_id426) & (i_id426 < (c + 1))) \<longrightarrow> ((Znth i_id426 piles 0) = 1)))\<rceil>\<^sub>p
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
      (\<forall> i_id428::int. (((0 <= i_id428) & (i_id428 < c)) \<longrightarrow> ((Znth i_id428 piles 0) = 1))) \<longrightarrow>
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
      (\<forall> i_id429::int. (((0 <= i_id429) & (i_id429 < n)) \<longrightarrow> ((1 <= (Znth i_id429 piles 0)) & ((Znth i_id429 piles 0) <= 1000000000)))) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (\<forall> i_id430::int. (((0 <= i_id430) & (i_id430 < c)) \<longrightarrow> ((Znth i_id430 piles 0) = 1))) \<longrightarrow>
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
      (\<forall> i_id432::int. (((0 <= i_id432) & (i_id432 < c)) \<longrightarrow> ((Znth i_id432 piles 0) = 1))) \<longrightarrow>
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
      (\<forall> i_id434::int. (((0 <= i_id434) & (i_id434 < c)) \<longrightarrow> ((Znth i_id434 piles 0) = 1))) \<longrightarrow>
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
      (\<forall> i_id435::int. (((0 <= i_id435) & (i_id435 < n)) \<longrightarrow> ((1 <= (Znth i_id435 piles 0)) & ((Znth i_id435 piles 0) <= 1000000000)))) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= n) \<longrightarrow>
      (\<forall> i_id436::int. (((0 <= i_id436) & (i_id436 < c)) \<longrightarrow> ((Znth i_id436 piles 0) = 1))) \<longrightarrow>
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
      (\<forall> i_id438::int. (((0 <= i_id438) & (i_id438 < c)) \<longrightarrow> ((Znth i_id438 piles 0) = 1))) \<longrightarrow>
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
      (\<forall> i_id440::int. (((0 <= i_id440) & (i_id440 < c)) \<longrightarrow> ((Znth i_id440 piles 0) = 1))) \<longrightarrow>
      ((  (IntArray.full a n piles)) |-- (  \<lceil>(c < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength piles))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id441::int. (((0 <= i_id441) & (i_id441 < n)) \<longrightarrow> ((1 <= (Znth i_id441 piles 0)) & ((Znth i_id441 piles 0) <= 1000000000))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= c)\<rceil>\<^sub>p &&
  \<lceil>(c <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id442::int. (((0 <= i_id442) & (i_id442 < c)) \<longrightarrow> ((Znth i_id442 piles 0) = 1)))\<rceil>\<^sub>p
  &&  ((a + (c * sizeof(INT))) # INT |-> (Znth c piles 0))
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
