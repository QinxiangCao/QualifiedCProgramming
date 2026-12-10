theory P012_1326A_bad_ugly_numbers_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P012_1326A_bad_ugly_numbers_lib"
begin

named_theorems P012_1326A_bad_ugly_numbers_goal_vc_proofs "Primary VC proofs"

locale P012_1326A_bad_ugly_numbers_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (n::int) (out::int).
      ((1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  (&(''n'') # INT |-> n)
  ** (&(''out'') # PTR |-> out)
  ** (CharArray.undef_full out (100001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (n::int) (out::int).
      ((n = 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  (&(''n'') # INT |-> n)
  ** (&(''out'') # PTR |-> out)
  ** (CharArray.undef_full out (100001::int))) |-- (  \<lceil>((1::int) ~= (INT_MIN))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (n::int) (out::int).
      ((n = 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  (&(''n'') # INT |-> n)
  ** (&(''out'') # PTR |-> out)
  ** (CharArray.undef_full out (100001::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (n::int) (out::int).
      ((n ~= 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  (&(''n'') # INT |-> n)
  ** (&(''out'') # PTR |-> out)
  ** (CharArray.undef_full out (100001::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (n::int) (out::int).
      ((n ~= 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  (&(''n'') # INT |-> n)
  ** (&(''out'') # PTR |-> out)
  ** (CharArray.undef_full out (100001::int))) |-- (  \<lceil>(50 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 50)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (n::int) (out::int).
      ((n ~= 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (store_char (out + (0 * sizeof(CHAR))) 50)
  ** (CharArray.undef_seg out (1::int) (100001::int))
  ** (&(''n'') # INT |-> n)
  ** (&(''out'') # PTR |-> out)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (i + 1) (chars @ ((51::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (i + 1) (100001::int))
  ** (&(''n'') # INT |-> n)
  ** (&(''out'') # PTR |-> out)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (i + 1) (chars @ ((51::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (i + 1) (100001::int))
  ** (&(''n'') # INT |-> n)
  ** (&(''out'') # PTR |-> out)
  ** (&(''i'') # INT |-> i)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  (&(''n'') # INT |-> n)
  ** (&(''out'') # PTR |-> out)
  ** (&(''i'') # INT |-> i)
  ** (CharArray.seg out (0::int) i chars)
  ** (CharArray.undef_seg out i (100001::int))) |-- (  \<lceil>(51 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 51)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  (&(''n'') # INT |-> n)
  ** (&(''out'') # PTR |-> out)
  ** (CharArray.seg out (0::int) i chars)
  ** (CharArray.undef_seg out i (100001::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (n::int) (out::int).
      ((n ~= 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  (store_char (out + (0 * sizeof(CHAR))) 50)
  ** (CharArray.undef_seg out (1::int) (100001::int))) |-- (  EX chars::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars) = 1)\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 chars 0) = 50)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((1 <= k) & (k < 1)) \<longrightarrow> ((Znth k chars 0) = 51)))\<rceil>\<^sub>p
  &&  (CharArray.seg out (0::int) (1::int) chars)
  ** (CharArray.undef_seg out (1::int) (100001::int))))))) \<or>
(
(\<forall> (n::int) (out::int).
      ((n ~= 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  (store_char (out + (0 * sizeof(CHAR))) 50)) |-- (  EX chars::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>((1::int) <= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars) = 1)\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 chars 0) = 50)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id407::int. (((1 <= k_id407) & (k_id407 < 1)) \<longrightarrow> ((Znth k_id407 chars 0) = 51)))\<rceil>\<^sub>p
  &&  (CharArray.seg out (0::int) (1::int) chars))))))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (i + 1) (chars @ ((51::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (i + 1) (100001::int))) |-- (  EX chars_2::(int list).
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars_2) = (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 chars_2 0) = 50)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id409::int. (((1 <= k_id409) & (k_id409 < (i + 1))) \<longrightarrow> ((Znth k_id409 chars_2 0) = 51)))\<rceil>\<^sub>p
  &&  (CharArray.seg out (0::int) (i + 1) chars_2)
  ** (CharArray.undef_seg out (i + 1) (100001::int))))))) \<or>
(
(\<forall> (n::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k_id410::int. (((1 <= k_id410) & (k_id410 < i)) \<longrightarrow> ((Znth k_id410 chars 0) = 51))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id411::int. (((1 <= k_id411) & (k_id411 < (i + 1))) \<longrightarrow> ((Znth k_id411 (chars @ ((51::int) # ([] :: int list))) 0) = 51)))\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 (chars @ ((51::int) # ([] :: int list))) 0) = 50)\<rceil>\<^sub>p &&
  \<lceil>((Zlength (chars @ ((51::int) # ([] :: int list)))) = (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (n::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      (\<forall> k_id413::int. (((1 <= k_id413) & (k_id413 < (i + 1))) \<longrightarrow> ((Znth k_id413 (chars @ ((51::int) # ([] :: int list))) 0) = 51)))))"

abbreviation solver_entail_wit_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (n::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((Znth 0 (chars @ ((51::int) # ([] :: int list))) 0) = 50)))"

abbreviation solver_entail_wit_2_split_goal_3 :: "bool" where
  "solver_entail_wit_2_split_goal_3 \<equiv>
    (\<forall> (n::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((Zlength (chars @ ((51::int) # ([] :: int list)))) = (i + 1))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (i + 1) (chars @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (i + 1) (100001::int))) |-- (  EX digits::(int list). EX chars_2::(int list).
  \<lceil>(Spec n (Some digits :: ((int list) option)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars_2) = (Zlength digits))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id417::int. (((0 <= i_id417) & (i_id417 < (Zlength digits))) \<longrightarrow> ((Znth i_id417 chars_2 0) = ((Znth i_id417 digits 0) + 48))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength digits))\<rceil>\<^sub>p
  &&  (CharArray.full out ((Zlength chars_2) + 1) (chars_2 @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength chars_2) + 1) (100001::int))))))) \<or>
(
(\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k_id418::int. (((1 <= k_id418) & (k_id418 < i)) \<longrightarrow> ((Znth k_id418 chars 0) = 51))) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (i + 1) (chars @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (i + 1) (100001::int))) |-- (  EX digits::(int list). EX chars_2::(int list).
  \<lceil>(Spec n (Some digits :: ((int list) option)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars_2) = (Zlength digits))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id419::int. (((0 <= i_id419) & (i_id419 < (Zlength digits))) \<longrightarrow> ((Znth i_id419 chars_2 0) = ((Znth i_id419 digits 0) + 48))))\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength digits))\<rceil>\<^sub>p
  &&  (CharArray.full out ((Zlength chars_2) + 1) (chars_2 @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength chars_2) + 1) (100001::int)))))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (\<forall> (n::int) (out::int).
      ((n = 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  (CharArray.undef_full out (100001::int))) |-- (  (\<lceil>((-(1::int)) = (-1))\<rceil>\<^sub>p &&
  \<lceil>(Spec n (None :: ((int list) option)))\<rceil>\<^sub>p
  &&  (CharArray.undef_full out (100001::int)))
  ||
  (EX digits::(int list). EX chars::(int list).
  \<lceil>(Spec n (Some digits :: ((int list) option)))\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars) = (Zlength digits))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i::int. (((0 <= i) & (i < (Zlength digits))) \<longrightarrow> ((Znth i chars 0) = ((Znth i digits 0) + 48))))\<rceil>\<^sub>p &&
  \<lceil>((-1) = (Zlength digits))\<rceil>\<^sub>p
  &&  (CharArray.full out ((Zlength chars) + 1) (chars @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength chars) + 1) (100001::int)))))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (n::int) (out::int).
      ((n ~= 1) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      ((  (CharArray.undef_full out (100001::int))) |-- (  \<lceil>(n ~= 1)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p
  &&  (undef_store_char (out + (0 * sizeof(CHAR))))
  ** (CharArray.undef_seg out (1::int) (100001::int))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  (CharArray.seg out (0::int) i chars)
  ** (CharArray.undef_seg out i (100001::int))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars) = i)\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 chars 0) = 50)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id422::int. (((1 <= k_id422) & (k_id422 < i)) \<longrightarrow> ((Znth k_id422 chars 0) = 51)))\<rceil>\<^sub>p
  &&  (undef_store_char (out + (i * sizeof(CHAR))))
  ** (CharArray.undef_seg out (i + 1) (100001::int))
  ** (CharArray.seg out (0::int) i chars)))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (n::int) (out::int) (chars::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (2 <= n) \<longrightarrow>
      (n <= 100000) \<longrightarrow>
      (1 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((Zlength chars) = i) \<longrightarrow>
      ((Znth 0 chars 0) = 50) \<longrightarrow>
      (\<forall> k::int. (((1 <= k) & (k < i)) \<longrightarrow> ((Znth k chars 0) = 51))) \<longrightarrow>
      ((  (CharArray.seg out (0::int) i chars)
  ** (CharArray.undef_seg out i (100001::int))) |-- (  \<lceil>(i >= n)\<rceil>\<^sub>p &&
  \<lceil>(2 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(1 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>((Zlength chars) = i)\<rceil>\<^sub>p &&
  \<lceil>((Znth 0 chars 0) = 50)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id424::int. (((1 <= k_id424) & (k_id424 < i)) \<longrightarrow> ((Znth k_id424 chars 0) = 51)))\<rceil>\<^sub>p
  &&  (undef_store_char (out + (n * sizeof(CHAR))))
  ** (CharArray.undef_missing_i out n i (100001::int))
  ** (CharArray.seg out (0::int) i chars)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.undef_missing_i", "None", "CharArray.full", "Some", "Spec", "CharArray.seg", "Zlength", "CharArray.undef_seg", "CharArray.undef_full"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P012_1326A_bad_ugly_numbers_goal_Operations 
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
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"

end
