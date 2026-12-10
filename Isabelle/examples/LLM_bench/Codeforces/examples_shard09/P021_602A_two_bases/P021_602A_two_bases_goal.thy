theory P021_602A_two_bases_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P021_602A_two_bases_lib"
begin

named_theorems P021_602A_two_bases_goal_vc_proofs "Primary VC proofs"

locale P021_602A_two_bases_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation numeral_value_safety_wit_1 :: "bool" where
  "numeral_value_safety_wit_1 \<equiv>
    (\<forall> (digits::(int list)) (d::int) (n::int) (b::int).
      ((1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      ((  (undef_store_int64 &(''v''))
  ** (&(''d'') # PTR |-> d)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # INT |-> b)
  ** (IntArray.full d n digits)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation numeral_value_safety_wit_2 :: "bool" where
  "numeral_value_safety_wit_2 \<equiv>
    (\<forall> (digits::(int list)) (d::int) (n::int) (b::int).
      ((1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (store_int64 &(''v'') 0)
  ** (&(''d'') # PTR |-> d)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # INT |-> b)
  ** (IntArray.full d n digits)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation numeral_value_safety_wit_3 :: "bool" where
  "numeral_value_safety_wit_3 \<equiv>
    (\<forall> (digits::(int list)) (d::int) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  (IntArray.full d n digits)
  ** (&(''d'') # PTR |-> d)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''v'') ((v * b) + (Znth i digits 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation numeral_value_safety_wit_4 :: "bool" where
  "numeral_value_safety_wit_4 \<equiv>
    (\<forall> (digits::(int list)) (d::int) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  (IntArray.full d n digits)
  ** (&(''d'') # PTR |-> d)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''v'') ((v * b) + (Znth i digits 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation numeral_value_safety_wit_5 :: "bool" where
  "numeral_value_safety_wit_5 \<equiv>
    (
(\<forall> (digits::(int list)) (d::int) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  (IntArray.full d n digits)
  ** (&(''d'') # PTR |-> d)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''v'') v)) |-- (  \<lceil>(((v * b) + (Znth i digits 0)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= ((v * b) + (Znth i digits 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (digits::(int list)) (d::int) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k_id456::int. (((0 <= k_id456) & (k_id456 < n)) \<longrightarrow> ((0 <= (Znth k_id456 digits 0)) & ((Znth k_id456 digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  (IntArray.full d n digits)
  ** (&(''d'') # PTR |-> d)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''v'') v)) |-- (  \<lceil>(((v * b) + (Znth i digits 0)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= ((v * b) + (Znth i digits 0)))\<rceil>\<^sub>p)))))"

abbreviation numeral_value_safety_wit_5_split_goal_1 :: "bool" where
  "numeral_value_safety_wit_5_split_goal_1 \<equiv>
    (\<forall> (digits::(int list)) (d::int) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  (IntArray.full d n digits)
  ** (&(''d'') # PTR |-> d)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''v'') v)) |-- (  \<lceil>(((v * b) + (Znth i digits 0)) <= 9223372036854775807)\<rceil>\<^sub>p))))"

abbreviation numeral_value_safety_wit_5_split_goal_2 :: "bool" where
  "numeral_value_safety_wit_5_split_goal_2 \<equiv>
    (\<forall> (digits::(int list)) (d::int) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  (IntArray.full d n digits)
  ** (&(''d'') # PTR |-> d)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''v'') v)) |-- (  \<lceil>((-9223372036854775808) <= ((v * b) + (Znth i digits 0)))\<rceil>\<^sub>p))))"

abbreviation numeral_value_safety_wit_6 :: "bool" where
  "numeral_value_safety_wit_6 \<equiv>
    (
(\<forall> (digits::(int list)) (d::int) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  (&(''d'') # PTR |-> d)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''v'') v)
  ** (IntArray.full d n digits)) |-- (  \<lceil>((v * b) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (v * b))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (digits::(int list)) (d::int) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k_id460::int. (((0 <= k_id460) & (k_id460 < n)) \<longrightarrow> ((0 <= (Znth k_id460 digits 0)) & ((Znth k_id460 digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  (&(''d'') # PTR |-> d)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''v'') v)
  ** (IntArray.full d n digits)) |-- (  \<lceil>((v * b) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (v * b))\<rceil>\<^sub>p)))))"

abbreviation numeral_value_safety_wit_6_split_goal_1 :: "bool" where
  "numeral_value_safety_wit_6_split_goal_1 \<equiv>
    (\<forall> (digits::(int list)) (d::int) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  (&(''d'') # PTR |-> d)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''v'') v)
  ** (IntArray.full d n digits)) |-- (  \<lceil>((v * b) <= 9223372036854775807)\<rceil>\<^sub>p))))"

abbreviation numeral_value_safety_wit_6_split_goal_2 :: "bool" where
  "numeral_value_safety_wit_6_split_goal_2 \<equiv>
    (\<forall> (digits::(int list)) (d::int) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  (&(''d'') # PTR |-> d)
  ** (&(''n'') # INT |-> n)
  ** (&(''b'') # INT |-> b)
  ** (&(''i'') # INT |-> i)
  ** (store_int64 &(''v'') v)
  ** (IntArray.full d n digits)) |-- (  \<lceil>((-9223372036854775808) <= (v * b))\<rceil>\<^sub>p))))"

abbreviation numeral_value_entail_wit_1 :: "bool" where
  "numeral_value_entail_wit_1 \<equiv>
    (
(\<forall> (digits::(int list)) (d::int) (n::int) (b::int).
      ((1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      ((  (IntArray.full d n digits)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 10)\<rceil>\<^sub>p &&
  \<lceil>(2 <= b)\<rceil>\<^sub>p &&
  \<lceil>(b <= 40)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength digits))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id464::int. (((0 <= k_id464) & (k_id464 < n)) \<longrightarrow> ((0 <= (Znth k_id464 digits 0)) & ((Znth k_id464 digits 0) < b))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 = (numeral b (sublist (0::int) (0::int) digits :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((zpow (40::int) (0::int) :: int) - 1))\<rceil>\<^sub>p
  &&  (IntArray.full d n digits)))))) \<or>
(
(\<forall> (digits::(int list)) (n::int) (b::int).
      ((1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k_id465::int. (((0 <= k_id465) & (k_id465 < n)) \<longrightarrow> ((0 <= (Znth k_id465 digits 0)) & ((Znth k_id465 digits 0) < b)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 <= ((zpow (40::int) (0::int) :: int) - 1))\<rceil>\<^sub>p &&
  \<lceil>(0 = (numeral b (sublist (0::int) (0::int) digits :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation numeral_value_entail_wit_1_split_goal_1 :: "bool" where
  "numeral_value_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (digits::(int list)) (n::int) (b::int).
      ((1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 <= ((zpow (40::int) (0::int) :: int) - 1))))"

abbreviation numeral_value_entail_wit_1_split_goal_2 :: "bool" where
  "numeral_value_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (digits::(int list)) (n::int) (b::int).
      ((1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 = (numeral b (sublist (0::int) (0::int) digits :: (int list)) :: int))))"

abbreviation numeral_value_entail_wit_2 :: "bool" where
  "numeral_value_entail_wit_2 \<equiv>
    (
(\<forall> (digits::(int list)) (d::int) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  (IntArray.full d n digits)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 10)\<rceil>\<^sub>p &&
  \<lceil>(2 <= b)\<rceil>\<^sub>p &&
  \<lceil>(b <= 40)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength digits))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id469::int. (((0 <= k_id469) & (k_id469 < n)) \<longrightarrow> ((0 <= (Znth k_id469 digits 0)) & ((Znth k_id469 digits 0) < b))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(((v * b) + (Znth i digits 0)) = (numeral b (sublist (0::int) (i + 1) digits :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((v * b) + (Znth i digits 0)))\<rceil>\<^sub>p &&
  \<lceil>(((v * b) + (Znth i digits 0)) <= ((zpow (40::int) (i + 1) :: int) - 1))\<rceil>\<^sub>p
  &&  (IntArray.full d n digits)))))) \<or>
(
(\<forall> (digits::(int list)) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k_id470::int. (((0 <= k_id470) & (k_id470 < n)) \<longrightarrow> ((0 <= (Znth k_id470 digits 0)) & ((Znth k_id470 digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((v * b) + (Znth i digits 0)) <= ((zpow (40::int) (i + 1) :: int) - 1))\<rceil>\<^sub>p &&
  \<lceil>(((v * b) + (Znth i digits 0)) = (numeral b (sublist (0::int) (i + 1) digits :: (int list)) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation numeral_value_entail_wit_2_split_goal_1 :: "bool" where
  "numeral_value_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (digits::(int list)) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      (((v * b) + (Znth i digits 0)) <= ((zpow (40::int) (i + 1) :: int) - 1))))"

abbreviation numeral_value_entail_wit_2_split_goal_2 :: "bool" where
  "numeral_value_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (digits::(int list)) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      (((v * b) + (Znth i digits 0)) = (numeral b (sublist (0::int) (i + 1) digits :: (int list)) :: int))))"

abbreviation numeral_value_return_wit_1 :: "bool" where
  "numeral_value_return_wit_1 \<equiv>
    (
(\<forall> (digits::(int list)) (d::int) (n::int) (b::int) (i::int) (v::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  (IntArray.full d n digits)) |-- (  \<lceil>(v = (numeral b digits :: int))\<rceil>\<^sub>p
  &&  (IntArray.full d n digits)))))) \<or>
(
(\<forall> (digits::(int list)) (n::int) (b::int) (i::int) (v::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k_id474::int. (((0 <= k_id474) & (k_id474 < n)) \<longrightarrow> ((0 <= (Znth k_id474 digits 0)) & ((Znth k_id474 digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(v = (numeral b digits :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation numeral_value_return_wit_1_split_goal_1 :: "bool" where
  "numeral_value_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (digits::(int list)) (n::int) (b::int) (i::int) (v::int).
      ((i >= n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      (v = (numeral b digits :: int))))"

abbreviation numeral_value_partial_solve_wit_1 :: "bool" where
  "numeral_value_partial_solve_wit_1 \<equiv>
    (\<forall> (digits::(int list)) (d::int) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  (IntArray.full d n digits)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 10)\<rceil>\<^sub>p &&
  \<lceil>(2 <= b)\<rceil>\<^sub>p &&
  \<lceil>(b <= 40)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength digits))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id477::int. (((0 <= k_id477) & (k_id477 < n)) \<longrightarrow> ((0 <= (Znth k_id477 digits 0)) & ((Znth k_id477 digits 0) < b))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(v = (numeral b (sublist (0::int) i digits :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= v)\<rceil>\<^sub>p &&
  \<lceil>(v <= ((zpow (40::int) i :: int) - 1))\<rceil>\<^sub>p
  &&  ((d + (i * sizeof(INT))) # INT |-> (Znth i digits 0))
  ** (IntArray.missing_i d i (0::int) n digits)))))"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (x_digits::(int list)) (y_digits::(int list)) (bx::int) (basey::int) (x::int) (n::int) (y::int) (m::int) (retval::int) (retval_2::int).
      ((retval < retval_2) \<longrightarrow>
      (retval_2 = (numeral basey y_digits :: int)) \<longrightarrow>
      (retval = (numeral bx x_digits :: int)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 10) \<longrightarrow>
      (2 <= bx) \<longrightarrow>
      (bx <= 40) \<longrightarrow>
      (2 <= basey) \<longrightarrow>
      (basey <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id479::int. (((0 <= i_id479) & (i_id479 < m)) \<longrightarrow> ((0 <= (Znth i_id479 y_digits 0)) & ((Znth i_id479 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      ((  (IntArray.full y m y_digits)
  ** (store_int64 &(''vy'') retval_2)
  ** (IntArray.full x n x_digits)
  ** (store_int64 &(''vx'') retval)
  ** (&(''bx'') # INT |-> bx)
  ** (&(''basey'') # INT |-> basey)
  ** (&(''x'') # PTR |-> x)
  ** (&(''n'') # INT |-> n)
  ** (&(''y'') # PTR |-> y)
  ** (&(''m'') # INT |-> m)) |-- (  \<lceil>(60 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 60)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (x_digits::(int list)) (y_digits::(int list)) (bx::int) (basey::int) (x::int) (n::int) (y::int) (m::int) (retval::int) (retval_2::int).
      ((retval > retval_2) \<longrightarrow>
      (retval >= retval_2) \<longrightarrow>
      (retval_2 = (numeral basey y_digits :: int)) \<longrightarrow>
      (retval = (numeral bx x_digits :: int)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 10) \<longrightarrow>
      (2 <= bx) \<longrightarrow>
      (bx <= 40) \<longrightarrow>
      (2 <= basey) \<longrightarrow>
      (basey <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id481::int. (((0 <= i_id481) & (i_id481 < m)) \<longrightarrow> ((0 <= (Znth i_id481 y_digits 0)) & ((Znth i_id481 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      ((  (IntArray.full y m y_digits)
  ** (store_int64 &(''vy'') retval_2)
  ** (IntArray.full x n x_digits)
  ** (store_int64 &(''vx'') retval)
  ** (&(''bx'') # INT |-> bx)
  ** (&(''basey'') # INT |-> basey)
  ** (&(''x'') # PTR |-> x)
  ** (&(''n'') # INT |-> n)
  ** (&(''y'') # PTR |-> y)
  ** (&(''m'') # INT |-> m)) |-- (  \<lceil>(62 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 62)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (x_digits::(int list)) (y_digits::(int list)) (bx::int) (basey::int) (x::int) (n::int) (y::int) (m::int) (retval::int) (retval_2::int).
      ((retval <= retval_2) \<longrightarrow>
      (retval >= retval_2) \<longrightarrow>
      (retval_2 = (numeral basey y_digits :: int)) \<longrightarrow>
      (retval = (numeral bx x_digits :: int)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 10) \<longrightarrow>
      (2 <= bx) \<longrightarrow>
      (bx <= 40) \<longrightarrow>
      (2 <= basey) \<longrightarrow>
      (basey <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id483::int. (((0 <= i_id483) & (i_id483 < m)) \<longrightarrow> ((0 <= (Znth i_id483 y_digits 0)) & ((Znth i_id483 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      ((  (IntArray.full y m y_digits)
  ** (store_int64 &(''vy'') retval_2)
  ** (IntArray.full x n x_digits)
  ** (store_int64 &(''vx'') retval)
  ** (&(''bx'') # INT |-> bx)
  ** (&(''basey'') # INT |-> basey)
  ** (&(''x'') # PTR |-> x)
  ** (&(''n'') # INT |-> n)
  ** (&(''y'') # PTR |-> y)
  ** (&(''m'') # INT |-> m)) |-- (  \<lceil>(61 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 61)\<rceil>\<^sub>p))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (x_digits::(int list)) (y_digits::(int list)) (bx::int) (basey::int) (x::int) (n::int) (y::int) (m::int) (retval::int) (retval_2::int).
      ((retval < retval_2) \<longrightarrow>
      (retval_2 = (numeral basey y_digits :: int)) \<longrightarrow>
      (retval = (numeral bx x_digits :: int)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 10) \<longrightarrow>
      (2 <= bx) \<longrightarrow>
      (bx <= 40) \<longrightarrow>
      (2 <= basey) \<longrightarrow>
      (basey <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id485::int. (((0 <= i_id485) & (i_id485 < m)) \<longrightarrow> ((0 <= (Znth i_id485 y_digits 0)) & ((Znth i_id485 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      ((  (IntArray.full y m y_digits)
  ** (IntArray.full x n x_digits)) |-- (  \<lceil>(Spec bx basey x_digits y_digits (60::int))\<rceil>\<^sub>p
  &&  (IntArray.full x n x_digits)
  ** (IntArray.full y m y_digits)))))) \<or>
(
(\<forall> (x_digits::(int list)) (y_digits::(int list)) (bx::int) (basey::int) (n::int) (m::int) (retval::int) (retval_2::int).
      ((retval < retval_2) \<longrightarrow>
      (retval_2 = (numeral basey y_digits :: int)) \<longrightarrow>
      (retval = (numeral bx x_digits :: int)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 10) \<longrightarrow>
      (2 <= bx) \<longrightarrow>
      (bx <= 40) \<longrightarrow>
      (2 <= basey) \<longrightarrow>
      (basey <= 40) \<longrightarrow>
      (\<forall> i_id486::int. (((0 <= i_id486) & (i_id486 < n)) \<longrightarrow> ((0 <= (Znth i_id486 x_digits 0)) & ((Znth i_id486 x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id487::int. (((0 <= i_id487) & (i_id487 < m)) \<longrightarrow> ((0 <= (Znth i_id487 y_digits 0)) & ((Znth i_id487 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bx basey x_digits y_digits (60::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (x_digits::(int list)) (y_digits::(int list)) (bx::int) (basey::int) (n::int) (m::int) (retval::int) (retval_2::int).
      ((retval < retval_2) \<longrightarrow>
      (retval_2 = (numeral basey y_digits :: int)) \<longrightarrow>
      (retval = (numeral bx x_digits :: int)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 10) \<longrightarrow>
      (2 <= bx) \<longrightarrow>
      (bx <= 40) \<longrightarrow>
      (2 <= basey) \<longrightarrow>
      (basey <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id489::int. (((0 <= i_id489) & (i_id489 < m)) \<longrightarrow> ((0 <= (Znth i_id489 y_digits 0)) & ((Znth i_id489 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      (Spec bx basey x_digits y_digits (60::int))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (x_digits::(int list)) (y_digits::(int list)) (bx::int) (basey::int) (x::int) (n::int) (y::int) (m::int) (retval::int) (retval_2::int).
      ((retval > retval_2) \<longrightarrow>
      (retval >= retval_2) \<longrightarrow>
      (retval_2 = (numeral basey y_digits :: int)) \<longrightarrow>
      (retval = (numeral bx x_digits :: int)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 10) \<longrightarrow>
      (2 <= bx) \<longrightarrow>
      (bx <= 40) \<longrightarrow>
      (2 <= basey) \<longrightarrow>
      (basey <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id491::int. (((0 <= i_id491) & (i_id491 < m)) \<longrightarrow> ((0 <= (Znth i_id491 y_digits 0)) & ((Znth i_id491 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      ((  (IntArray.full y m y_digits)
  ** (IntArray.full x n x_digits)) |-- (  \<lceil>(Spec bx basey x_digits y_digits (62::int))\<rceil>\<^sub>p
  &&  (IntArray.full x n x_digits)
  ** (IntArray.full y m y_digits)))))) \<or>
(
(\<forall> (x_digits::(int list)) (y_digits::(int list)) (bx::int) (basey::int) (n::int) (m::int) (retval::int) (retval_2::int).
      ((retval > retval_2) \<longrightarrow>
      (retval >= retval_2) \<longrightarrow>
      (retval_2 = (numeral basey y_digits :: int)) \<longrightarrow>
      (retval = (numeral bx x_digits :: int)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 10) \<longrightarrow>
      (2 <= bx) \<longrightarrow>
      (bx <= 40) \<longrightarrow>
      (2 <= basey) \<longrightarrow>
      (basey <= 40) \<longrightarrow>
      (\<forall> i_id492::int. (((0 <= i_id492) & (i_id492 < n)) \<longrightarrow> ((0 <= (Znth i_id492 x_digits 0)) & ((Znth i_id492 x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id493::int. (((0 <= i_id493) & (i_id493 < m)) \<longrightarrow> ((0 <= (Znth i_id493 y_digits 0)) & ((Znth i_id493 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bx basey x_digits y_digits (62::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (x_digits::(int list)) (y_digits::(int list)) (bx::int) (basey::int) (n::int) (m::int) (retval::int) (retval_2::int).
      ((retval > retval_2) \<longrightarrow>
      (retval >= retval_2) \<longrightarrow>
      (retval_2 = (numeral basey y_digits :: int)) \<longrightarrow>
      (retval = (numeral bx x_digits :: int)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 10) \<longrightarrow>
      (2 <= bx) \<longrightarrow>
      (bx <= 40) \<longrightarrow>
      (2 <= basey) \<longrightarrow>
      (basey <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id495::int. (((0 <= i_id495) & (i_id495 < m)) \<longrightarrow> ((0 <= (Znth i_id495 y_digits 0)) & ((Znth i_id495 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      (Spec bx basey x_digits y_digits (62::int))))"

abbreviation solver_return_wit_3 :: "bool" where
  "solver_return_wit_3 \<equiv>
    (
(\<forall> (x_digits::(int list)) (y_digits::(int list)) (bx::int) (basey::int) (x::int) (n::int) (y::int) (m::int) (retval::int) (retval_2::int).
      ((retval <= retval_2) \<longrightarrow>
      (retval >= retval_2) \<longrightarrow>
      (retval_2 = (numeral basey y_digits :: int)) \<longrightarrow>
      (retval = (numeral bx x_digits :: int)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 10) \<longrightarrow>
      (2 <= bx) \<longrightarrow>
      (bx <= 40) \<longrightarrow>
      (2 <= basey) \<longrightarrow>
      (basey <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id497::int. (((0 <= i_id497) & (i_id497 < m)) \<longrightarrow> ((0 <= (Znth i_id497 y_digits 0)) & ((Znth i_id497 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      ((  (IntArray.full y m y_digits)
  ** (IntArray.full x n x_digits)) |-- (  \<lceil>(Spec bx basey x_digits y_digits (61::int))\<rceil>\<^sub>p
  &&  (IntArray.full x n x_digits)
  ** (IntArray.full y m y_digits)))))) \<or>
(
(\<forall> (x_digits::(int list)) (y_digits::(int list)) (bx::int) (basey::int) (n::int) (m::int) (retval::int) (retval_2::int).
      ((retval <= retval_2) \<longrightarrow>
      (retval >= retval_2) \<longrightarrow>
      (retval_2 = (numeral basey y_digits :: int)) \<longrightarrow>
      (retval = (numeral bx x_digits :: int)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 10) \<longrightarrow>
      (2 <= bx) \<longrightarrow>
      (bx <= 40) \<longrightarrow>
      (2 <= basey) \<longrightarrow>
      (basey <= 40) \<longrightarrow>
      (\<forall> i_id498::int. (((0 <= i_id498) & (i_id498 < n)) \<longrightarrow> ((0 <= (Znth i_id498 x_digits 0)) & ((Znth i_id498 x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id499::int. (((0 <= i_id499) & (i_id499 < m)) \<longrightarrow> ((0 <= (Znth i_id499 y_digits 0)) & ((Znth i_id499 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec bx basey x_digits y_digits (61::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_3_split_goal_1 :: "bool" where
  "solver_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (x_digits::(int list)) (y_digits::(int list)) (bx::int) (basey::int) (n::int) (m::int) (retval::int) (retval_2::int).
      ((retval <= retval_2) \<longrightarrow>
      (retval >= retval_2) \<longrightarrow>
      (retval_2 = (numeral basey y_digits :: int)) \<longrightarrow>
      (retval = (numeral bx x_digits :: int)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 10) \<longrightarrow>
      (2 <= bx) \<longrightarrow>
      (bx <= 40) \<longrightarrow>
      (2 <= basey) \<longrightarrow>
      (basey <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id501::int. (((0 <= i_id501) & (i_id501 < m)) \<longrightarrow> ((0 <= (Znth i_id501 y_digits 0)) & ((Znth i_id501 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      (Spec bx basey x_digits y_digits (61::int))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (x_digits::(int list)) (y_digits::(int list)) (bx::int) (basey::int) (x::int) (n::int) (y::int) (m::int).
      ((1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 10) \<longrightarrow>
      (2 <= bx) \<longrightarrow>
      (bx <= 40) \<longrightarrow>
      (2 <= basey) \<longrightarrow>
      (basey <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id503::int. (((0 <= i_id503) & (i_id503 < m)) \<longrightarrow> ((0 <= (Znth i_id503 y_digits 0)) & ((Znth i_id503 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      ((  (IntArray.full x n x_digits)
  ** (IntArray.full y m y_digits)) |-- (  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 10)\<rceil>\<^sub>p &&
  \<lceil>(2 <= bx)\<rceil>\<^sub>p &&
  \<lceil>(bx <= 40)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength x_digits))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k x_digits 0)) & ((Znth k x_digits 0) < bx))))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 10)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 10)\<rceil>\<^sub>p &&
  \<lceil>(2 <= bx)\<rceil>\<^sub>p &&
  \<lceil>(bx <= 40)\<rceil>\<^sub>p &&
  \<lceil>(2 <= basey)\<rceil>\<^sub>p &&
  \<lceil>(basey <= 40)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id505::int. (((0 <= i_id505) & (i_id505 < n)) \<longrightarrow> ((0 <= (Znth i_id505 x_digits 0)) & ((Znth i_id505 x_digits 0) < bx))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id506::int. (((0 <= i_id506) & (i_id506 < m)) \<longrightarrow> ((0 <= (Znth i_id506 y_digits 0)) & ((Znth i_id506 y_digits 0) < basey))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bx basey x_digits y_digits)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength x_digits))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength y_digits))\<rceil>\<^sub>p
  &&  (IntArray.full x n x_digits)
  ** (IntArray.full y m y_digits)))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (x_digits::(int list)) (y_digits::(int list)) (bx::int) (basey::int) (x::int) (n::int) (y::int) (m::int) (retval::int).
      ((retval = (numeral bx x_digits :: int)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (1 <= m) \<longrightarrow>
      (m <= 10) \<longrightarrow>
      (2 <= bx) \<longrightarrow>
      (bx <= 40) \<longrightarrow>
      (2 <= basey) \<longrightarrow>
      (basey <= 40) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < n)) \<longrightarrow> ((0 <= (Znth i x_digits 0)) & ((Znth i x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id508::int. (((0 <= i_id508) & (i_id508 < m)) \<longrightarrow> ((0 <= (Znth i_id508 y_digits 0)) & ((Znth i_id508 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      ((  (IntArray.full x n x_digits)
  ** (IntArray.full y m y_digits)) |-- (  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 10)\<rceil>\<^sub>p &&
  \<lceil>(2 <= basey)\<rceil>\<^sub>p &&
  \<lceil>(basey <= 40)\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength y_digits))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < m)) \<longrightarrow> ((0 <= (Znth k y_digits 0)) & ((Znth k y_digits 0) < basey))))\<rceil>\<^sub>p &&
  \<lceil>(retval = (numeral bx x_digits :: int))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 10)\<rceil>\<^sub>p &&
  \<lceil>(1 <= m)\<rceil>\<^sub>p &&
  \<lceil>(m <= 10)\<rceil>\<^sub>p &&
  \<lceil>(2 <= bx)\<rceil>\<^sub>p &&
  \<lceil>(bx <= 40)\<rceil>\<^sub>p &&
  \<lceil>(2 <= basey)\<rceil>\<^sub>p &&
  \<lceil>(basey <= 40)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id510::int. (((0 <= i_id510) & (i_id510 < n)) \<longrightarrow> ((0 <= (Znth i_id510 x_digits 0)) & ((Znth i_id510 x_digits 0) < bx))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id511::int. (((0 <= i_id511) & (i_id511 < m)) \<longrightarrow> ((0 <= (Znth i_id511 y_digits 0)) & ((Znth i_id511 y_digits 0) < basey))))\<rceil>\<^sub>p &&
  \<lceil>(Pre bx basey x_digits y_digits)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength x_digits))\<rceil>\<^sub>p &&
  \<lceil>(m = (Zlength y_digits))\<rceil>\<^sub>p
  &&  (IntArray.full y m y_digits)
  ** (IntArray.full x n x_digits)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Spec", "Pre", "IntArray.missing_i", "zpow", "sublist", "numeral", "IntArray.full", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P021_602A_two_bases_goal_Operations 
+
  assumes proof_of_numeral_value_safety_wit_1: "numeral_value_safety_wit_1"
  and proof_of_numeral_value_safety_wit_2: "numeral_value_safety_wit_2"
  and proof_of_numeral_value_safety_wit_3: "numeral_value_safety_wit_3"
  and proof_of_numeral_value_safety_wit_4: "numeral_value_safety_wit_4"
  and proof_of_numeral_value_safety_wit_5: "numeral_value_safety_wit_5"
  and proof_of_numeral_value_safety_wit_6: "numeral_value_safety_wit_6"
  and proof_of_numeral_value_entail_wit_1: "numeral_value_entail_wit_1"
  and proof_of_numeral_value_entail_wit_2: "numeral_value_entail_wit_2"
  and proof_of_numeral_value_return_wit_1: "numeral_value_return_wit_1"
  and proof_of_numeral_value_partial_solve_wit_1: "numeral_value_partial_solve_wit_1"
  and proof_of_solver_safety_wit_1: "solver_safety_wit_1"
  and proof_of_solver_safety_wit_2: "solver_safety_wit_2"
  and proof_of_solver_safety_wit_3: "solver_safety_wit_3"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_return_wit_3: "solver_return_wit_3"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"

end
