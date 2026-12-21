theory P021_602A_two_bases_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P021_602A_two_bases_lib"
begin

named_theorems P021_602A_two_bases_goal_vc_proofs "Primary VC proofs"

locale P021_602A_two_bases_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation numeral_value_safety_wit_1 :: "bool" where
  "numeral_value_safety_wit_1 \<equiv>
    (\<forall> (digits::(int list)) (d::int) (n::int) (b::int).
      ((1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < n)) \<longrightarrow> ((0 <= (Znth k digits 0)) & ((Znth k digits 0) < b)))) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''v''))
  ** ((cenv_variable_address qcp_selected_env ''d'') # PTR |-> d)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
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
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''v'') 0)
  ** ((cenv_variable_address qcp_selected_env ''d'') # PTR |-> d)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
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
  ** ((cenv_variable_address qcp_selected_env ''d'') # PTR |-> d)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''v'') ((v * b) + (Znth i digits 0)))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** ((cenv_variable_address qcp_selected_env ''d'') # PTR |-> d)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''v'') ((v * b) + (Znth i digits 0)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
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
  ** ((cenv_variable_address qcp_selected_env ''d'') # PTR |-> d)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''v'') v)) |-- (  \<lceil>(((v * b) + (Znth i digits 0)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= ((v * b) + (Znth i digits 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (digits::(int list)) (d::int) (n::int) (b::int) (i::int) (v::int).
      ((i < n) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10) \<longrightarrow>
      (2 <= b) \<longrightarrow>
      (b <= 40) \<longrightarrow>
      (n = (Zlength digits)) \<longrightarrow>
      (\<forall> k_id506::int. (((0 <= k_id506) & (k_id506 < n)) \<longrightarrow> ((0 <= (Znth k_id506 digits 0)) & ((Znth k_id506 digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  (IntArray.full d n digits)
  ** ((cenv_variable_address qcp_selected_env ''d'') # PTR |-> d)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''v'') v)) |-- (  \<lceil>(((v * b) + (Znth i digits 0)) <= 9223372036854775807)\<rceil>\<^sub>p &&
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
  ** ((cenv_variable_address qcp_selected_env ''d'') # PTR |-> d)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''v'') v)) |-- (  \<lceil>(((v * b) + (Znth i digits 0)) <= 9223372036854775807)\<rceil>\<^sub>p))))"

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
  ** ((cenv_variable_address qcp_selected_env ''d'') # PTR |-> d)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''v'') v)) |-- (  \<lceil>((-9223372036854775808) <= ((v * b) + (Znth i digits 0)))\<rceil>\<^sub>p))))"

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
      ((  ((cenv_variable_address qcp_selected_env ''d'') # PTR |-> d)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''v'') v)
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
      (\<forall> k_id510::int. (((0 <= k_id510) & (k_id510 < n)) \<longrightarrow> ((0 <= (Znth k_id510 digits 0)) & ((Znth k_id510 digits 0) < b)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (v = (numeral b (sublist (0::int) i digits :: (int list)) :: int)) \<longrightarrow>
      (0 <= v) \<longrightarrow>
      (v <= ((zpow (40::int) i :: int) - 1)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''d'') # PTR |-> d)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''v'') v)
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
      ((  ((cenv_variable_address qcp_selected_env ''d'') # PTR |-> d)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''v'') v)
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
      ((  ((cenv_variable_address qcp_selected_env ''d'') # PTR |-> d)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''v'') v)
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
  \<lceil>(\<forall> k_id514::int. (((0 <= k_id514) & (k_id514 < n)) \<longrightarrow> ((0 <= (Znth k_id514 digits 0)) & ((Znth k_id514 digits 0) < b))))\<rceil>\<^sub>p &&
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
      (\<forall> k_id515::int. (((0 <= k_id515) & (k_id515 < n)) \<longrightarrow> ((0 <= (Znth k_id515 digits 0)) & ((Znth k_id515 digits 0) < b)))) \<longrightarrow>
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
  \<lceil>(\<forall> k_id519::int. (((0 <= k_id519) & (k_id519 < n)) \<longrightarrow> ((0 <= (Znth k_id519 digits 0)) & ((Znth k_id519 digits 0) < b))))\<rceil>\<^sub>p &&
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
      (\<forall> k_id520::int. (((0 <= k_id520) & (k_id520 < n)) \<longrightarrow> ((0 <= (Znth k_id520 digits 0)) & ((Znth k_id520 digits 0) < b)))) \<longrightarrow>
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
      (\<forall> k_id524::int. (((0 <= k_id524) & (k_id524 < n)) \<longrightarrow> ((0 <= (Znth k_id524 digits 0)) & ((Znth k_id524 digits 0) < b)))) \<longrightarrow>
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
  \<lceil>(\<forall> k_id527::int. (((0 <= k_id527) & (k_id527 < n)) \<longrightarrow> ((0 <= (Znth k_id527 digits 0)) & ((Znth k_id527 digits 0) < b))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(v = (numeral b (sublist (0::int) i digits :: (int list)) :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= v)\<rceil>\<^sub>p &&
  \<lceil>(v <= ((zpow (40::int) i :: int) - 1))\<rceil>\<^sub>p
  &&  ((d + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_int)))) # INT |-> (Znth i digits 0))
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
      (\<forall> i_id529::int. (((0 <= i_id529) & (i_id529 < m)) \<longrightarrow> ((0 <= (Znth i_id529 y_digits 0)) & ((Znth i_id529 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      ((  (IntArray.full y m y_digits)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''vy'') retval_2)
  ** (IntArray.full x n x_digits)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''vx'') retval)
  ** ((cenv_variable_address qcp_selected_env ''bx'') # INT |-> bx)
  ** ((cenv_variable_address qcp_selected_env ''basey'') # INT |-> basey)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)) |-- (  \<lceil>(60 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id531::int. (((0 <= i_id531) & (i_id531 < m)) \<longrightarrow> ((0 <= (Znth i_id531 y_digits 0)) & ((Znth i_id531 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      ((  (IntArray.full y m y_digits)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''vy'') retval_2)
  ** (IntArray.full x n x_digits)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''vx'') retval)
  ** ((cenv_variable_address qcp_selected_env ''bx'') # INT |-> bx)
  ** ((cenv_variable_address qcp_selected_env ''basey'') # INT |-> basey)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)) |-- (  \<lceil>(62 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id533::int. (((0 <= i_id533) & (i_id533 < m)) \<longrightarrow> ((0 <= (Znth i_id533 y_digits 0)) & ((Znth i_id533 y_digits 0) < basey)))) \<longrightarrow>
      (Pre bx basey x_digits y_digits) \<longrightarrow>
      (n = (Zlength x_digits)) \<longrightarrow>
      (m = (Zlength y_digits)) \<longrightarrow>
      ((  (IntArray.full y m y_digits)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''vy'') retval_2)
  ** (IntArray.full x n x_digits)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''vx'') retval)
  ** ((cenv_variable_address qcp_selected_env ''bx'') # INT |-> bx)
  ** ((cenv_variable_address qcp_selected_env ''basey'') # INT |-> basey)
  ** ((cenv_variable_address qcp_selected_env ''x'') # PTR |-> x)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''y'') # PTR |-> y)
  ** ((cenv_variable_address qcp_selected_env ''m'') # INT |-> m)) |-- (  \<lceil>(61 <= INT_MAX)\<rceil>\<^sub>p &&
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
      (\<forall> i_id535::int. (((0 <= i_id535) & (i_id535 < m)) \<longrightarrow> ((0 <= (Znth i_id535 y_digits 0)) & ((Znth i_id535 y_digits 0) < basey)))) \<longrightarrow>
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
      (\<forall> i_id536::int. (((0 <= i_id536) & (i_id536 < n)) \<longrightarrow> ((0 <= (Znth i_id536 x_digits 0)) & ((Znth i_id536 x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id537::int. (((0 <= i_id537) & (i_id537 < m)) \<longrightarrow> ((0 <= (Znth i_id537 y_digits 0)) & ((Znth i_id537 y_digits 0) < basey)))) \<longrightarrow>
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
      (\<forall> i_id539::int. (((0 <= i_id539) & (i_id539 < m)) \<longrightarrow> ((0 <= (Znth i_id539 y_digits 0)) & ((Znth i_id539 y_digits 0) < basey)))) \<longrightarrow>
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
      (\<forall> i_id541::int. (((0 <= i_id541) & (i_id541 < m)) \<longrightarrow> ((0 <= (Znth i_id541 y_digits 0)) & ((Znth i_id541 y_digits 0) < basey)))) \<longrightarrow>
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
      (\<forall> i_id542::int. (((0 <= i_id542) & (i_id542 < n)) \<longrightarrow> ((0 <= (Znth i_id542 x_digits 0)) & ((Znth i_id542 x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id543::int. (((0 <= i_id543) & (i_id543 < m)) \<longrightarrow> ((0 <= (Znth i_id543 y_digits 0)) & ((Znth i_id543 y_digits 0) < basey)))) \<longrightarrow>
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
      (\<forall> i_id545::int. (((0 <= i_id545) & (i_id545 < m)) \<longrightarrow> ((0 <= (Znth i_id545 y_digits 0)) & ((Znth i_id545 y_digits 0) < basey)))) \<longrightarrow>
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
      (\<forall> i_id547::int. (((0 <= i_id547) & (i_id547 < m)) \<longrightarrow> ((0 <= (Znth i_id547 y_digits 0)) & ((Znth i_id547 y_digits 0) < basey)))) \<longrightarrow>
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
      (\<forall> i_id548::int. (((0 <= i_id548) & (i_id548 < n)) \<longrightarrow> ((0 <= (Znth i_id548 x_digits 0)) & ((Znth i_id548 x_digits 0) < bx)))) \<longrightarrow>
      (\<forall> i_id549::int. (((0 <= i_id549) & (i_id549 < m)) \<longrightarrow> ((0 <= (Znth i_id549 y_digits 0)) & ((Znth i_id549 y_digits 0) < basey)))) \<longrightarrow>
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
      (\<forall> i_id551::int. (((0 <= i_id551) & (i_id551 < m)) \<longrightarrow> ((0 <= (Znth i_id551 y_digits 0)) & ((Znth i_id551 y_digits 0) < basey)))) \<longrightarrow>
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
      (\<forall> i_id553::int. (((0 <= i_id553) & (i_id553 < m)) \<longrightarrow> ((0 <= (Znth i_id553 y_digits 0)) & ((Znth i_id553 y_digits 0) < basey)))) \<longrightarrow>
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
  \<lceil>(\<forall> i_id555::int. (((0 <= i_id555) & (i_id555 < n)) \<longrightarrow> ((0 <= (Znth i_id555 x_digits 0)) & ((Znth i_id555 x_digits 0) < bx))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id556::int. (((0 <= i_id556) & (i_id556 < m)) \<longrightarrow> ((0 <= (Znth i_id556 y_digits 0)) & ((Znth i_id556 y_digits 0) < basey))))\<rceil>\<^sub>p &&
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
      (\<forall> i_id558::int. (((0 <= i_id558) & (i_id558 < m)) \<longrightarrow> ((0 <= (Znth i_id558 y_digits 0)) & ((Znth i_id558 y_digits 0) < basey)))) \<longrightarrow>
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
  \<lceil>(\<forall> i_id560::int. (((0 <= i_id560) & (i_id560 < n)) \<longrightarrow> ((0 <= (Znth i_id560 x_digits 0)) & ((Znth i_id560 x_digits 0) < bx))))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> i_id561::int. (((0 <= i_id561) & (i_id561 < m)) \<longrightarrow> ((0 <= (Znth i_id561 y_digits 0)) & ((Znth i_id561 y_digits 0) < basey))))\<rceil>\<^sub>p &&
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
