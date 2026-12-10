theory strcmp_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_string.Stdlib_StringLib" "Strategy_string.string_strategy_goal"
begin

named_theorems strcmp_goal_vc_proofs "Primary VC proofs"

locale strcmp_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

abbreviation strcmp_safety_wit_1 :: "bool" where
  "strcmp_safety_wit_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strcmp_safety_wit_2 :: "bool" where
  "strcmp_safety_wit_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strcmp_safety_wit_3 :: "bool" where
  "strcmp_safety_wit_3 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation strcmp_safety_wit_4 :: "bool" where
  "strcmp_safety_wit_4 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation strcmp_safety_wit_5 :: "bool" where
  "strcmp_safety_wit_5 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id584::int. (((0 <= k_id584) & (k_id584 < i)) \<longrightarrow> ((Znth k_id584 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id584 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p)))))"

abbreviation strcmp_safety_wit_5_split_goal_1 :: "bool" where
  "strcmp_safety_wit_5_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation strcmp_safety_wit_5_split_goal_2 :: "bool" where
  "strcmp_safety_wit_5_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))"

abbreviation strcmp_safety_wit_6 :: "bool" where
  "strcmp_safety_wit_6 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id588::int. (((0 <= k_id588) & (k_id588 < i)) \<longrightarrow> ((Znth k_id588 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id588 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p)))))"

abbreviation strcmp_safety_wit_6_split_goal_1 :: "bool" where
  "strcmp_safety_wit_6_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation strcmp_safety_wit_6_split_goal_2 :: "bool" where
  "strcmp_safety_wit_6_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))"

abbreviation strcmp_entail_wit_1 :: "bool" where
  "strcmp_entail_wit_1 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(valid_string str1)\<rceil>\<^sub>p &&
  \<lceil>(valid_string str2)\<rceil>\<^sub>p &&
  \<lceil>((string_length str1 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length str2 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str1 :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int))))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id592::int. (((0 <= k_id592) & (k_id592 < 0)) \<longrightarrow> ((Znth k_id592 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id592 (c_string str2 :: (int list)) (0::int) :: int))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str1 :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strcmp_entail_wit_1_split_goal_1 :: "bool" where
  "strcmp_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int))))))"

abbreviation strcmp_entail_wit_1_split_goal_2 :: "bool" where
  "strcmp_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= (string_length str2 :: int))))"

abbreviation strcmp_entail_wit_1_split_goal_3 :: "bool" where
  "strcmp_entail_wit_1_split_goal_3 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= (string_length str1 :: int))))"

abbreviation strcmp_entail_wit_2 :: "bool" where
  "strcmp_entail_wit_2 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(valid_string str1)\<rceil>\<^sub>p &&
  \<lceil>(valid_string str2)\<rceil>\<^sub>p &&
  \<lceil>((string_length str1 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length str2 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str1 :: int))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id595::int. (((0 <= k_id595) & (k_id595 < (i + 1))) \<longrightarrow> ((Znth k_id595 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id595 (c_string str2 :: (int list)) (0::int) :: int))))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id596::int. (((0 <= k_id596) & (k_id596 < i)) \<longrightarrow> ((Znth k_id596 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id596 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((i + 1) <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str1 :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strcmp_entail_wit_2_split_goal_1 :: "bool" where
  "strcmp_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((i + 1) <= (string_length str2 :: int))))"

abbreviation strcmp_entail_wit_2_split_goal_2 :: "bool" where
  "strcmp_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((i + 1) <= (string_length str1 :: int))))"

abbreviation strcmp_return_wit_1 :: "bool" where
  "strcmp_return_wit_1 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(strcmp_result str1 str2 ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id600::int. (((0 <= k_id600) & (k_id600 < i)) \<longrightarrow> ((Znth k_id600 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id600 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(strcmp_result str1 str2 (0 - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strcmp_return_wit_1_split_goal_1 :: "bool" where
  "strcmp_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      (strcmp_result str1 str2 (0 - (Znth i (c_string str2 :: (int list)) 0)))))"

abbreviation strcmp_return_wit_2 :: "bool" where
  "strcmp_return_wit_2 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(strcmp_result str1 str2 ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id603::int. (((0 <= k_id603) & (k_id603 < i)) \<longrightarrow> ((Znth k_id603 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id603 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(strcmp_result str1 str2 ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strcmp_return_wit_2_split_goal_1 :: "bool" where
  "strcmp_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      (strcmp_result str1 str2 ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))))"

abbreviation strncmp_safety_wit_1 :: "bool" where
  "strncmp_safety_wit_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_2 :: "bool" where
  "strncmp_safety_wit_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_3 :: "bool" where
  "strncmp_safety_wit_3 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_4 :: "bool" where
  "strncmp_safety_wit_4 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_5 :: "bool" where
  "strncmp_safety_wit_5 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_6 :: "bool" where
  "strncmp_safety_wit_6 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_7 :: "bool" where
  "strncmp_safety_wit_7 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_8 :: "bool" where
  "strncmp_safety_wit_8 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_9 :: "bool" where
  "strncmp_safety_wit_9 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id613::int. (((0 <= k_id613) & (k_id613 < i)) \<longrightarrow> ((Znth k_id613 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id613 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p)))))"

abbreviation strncmp_safety_wit_9_split_goal_1 :: "bool" where
  "strncmp_safety_wit_9_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_9_split_goal_2 :: "bool" where
  "strncmp_safety_wit_9_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_10 :: "bool" where
  "strncmp_safety_wit_10 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id617::int. (((0 <= k_id617) & (k_id617 < i)) \<longrightarrow> ((Znth k_id617 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id617 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p)))))"

abbreviation strncmp_safety_wit_10_split_goal_1 :: "bool" where
  "strncmp_safety_wit_10_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation strncmp_safety_wit_10_split_goal_2 :: "bool" where
  "strncmp_safety_wit_10_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s1'') # PTR |-> s1)
  ** (&(''s2'') # PTR |-> s2)
  ** (&(''n'') # INT |-> n)
  ** (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>((INT_MIN) <= ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p))))"

abbreviation strncmp_entail_wit_1 :: "bool" where
  "strncmp_entail_wit_1 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(valid_string str1)\<rceil>\<^sub>p &&
  \<lceil>(valid_string str2)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length str1 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length str2 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str1 :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int))))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (n::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id621::int. (((0 <= k_id621) & (k_id621 < 0)) \<longrightarrow> ((Znth k_id621 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id621 (c_string str2 :: (int list)) (0::int) :: int))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str1 :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncmp_entail_wit_1_split_goal_1 :: "bool" where
  "strncmp_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int))))))"

abbreviation strncmp_entail_wit_1_split_goal_2 :: "bool" where
  "strncmp_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= (string_length str2 :: int))))"

abbreviation strncmp_entail_wit_1_split_goal_3 :: "bool" where
  "strncmp_entail_wit_1_split_goal_3 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int).
      ((valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= (string_length str1 :: int))))"

abbreviation strncmp_entail_wit_2 :: "bool" where
  "strncmp_entail_wit_2 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(valid_string str1)\<rceil>\<^sub>p &&
  \<lceil>(valid_string str2)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length str1 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length str2 :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str1 :: int))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id624::int. (((0 <= k_id624) & (k_id624 < (i + 1))) \<longrightarrow> ((Znth k_id624 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id624 (c_string str2 :: (int list)) (0::int) :: int))))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id625::int. (((0 <= k_id625) & (k_id625 < i)) \<longrightarrow> ((Znth k_id625 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id625 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((i + 1) <= (string_length str2 :: int))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str1 :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncmp_entail_wit_2_split_goal_1 :: "bool" where
  "strncmp_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((i + 1) <= (string_length str2 :: int))))"

abbreviation strncmp_entail_wit_2_split_goal_2 :: "bool" where
  "strncmp_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      (((Znth i (c_string str1 :: (int list)) 0) = (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((i + 1) <= (string_length str1 :: int))))"

abbreviation strncmp_return_wit_1 :: "bool" where
  "strncmp_return_wit_1 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(strncmp_result str1 str2 n ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id629::int. (((0 <= k_id629) & (k_id629 < i)) \<longrightarrow> ((Znth k_id629 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id629 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(strncmp_result str1 str2 n (0 - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncmp_return_wit_1_split_goal_1 :: "bool" where
  "strncmp_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      (strncmp_result str1 str2 n (0 - (Znth i (c_string str2 :: (int list)) 0)))))"

abbreviation strncmp_return_wit_2 :: "bool" where
  "strncmp_return_wit_2 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(strncmp_result str1 str2 n ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id632::int. (((0 <= k_id632) & (k_id632 < i)) \<longrightarrow> ((Znth k_id632 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id632 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(strncmp_result str1 str2 n ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncmp_return_wit_2_split_goal_1 :: "bool" where
  "strncmp_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      ((i ~= n) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= (Znth i (c_string str2 :: (int list)) 0)) \<longrightarrow>
      ((Znth i (c_string str1 :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      (strncmp_result str1 str2 n ((Znth i (c_string str1 :: (int list)) 0) - (Znth i (c_string str2 :: (int list)) 0)))))"

abbreviation strncmp_return_wit_3 :: "bool" where
  "strncmp_return_wit_3 \<equiv>
    (
(\<forall> (str1::(int list)) (str2::(int list)) (s1::int) (s2::int) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  (store_string s1 str1)
  ** (store_string s2 str2)) |-- (  \<lceil>(strncmp_result str1 str2 n (0::int))\<rceil>\<^sub>p
  &&  (store_string s1 str1)
  ** (store_string s2 str2)))))) \<or>
(
(\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k_id635::int. (((0 <= k_id635) & (k_id635 < i)) \<longrightarrow> ((Znth k_id635 (c_string str1 :: (int list)) (0::int) :: int) = (Znth k_id635 (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(strncmp_result str1 str2 n (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncmp_return_wit_3_split_goal_1 :: "bool" where
  "strncmp_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (str1::(int list)) (str2::(int list)) (n::int) (i::int).
      ((i = n) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (valid_string str1) \<longrightarrow>
      (valid_string str2) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((string_length str1 :: int) < INT_MAX) \<longrightarrow>
      ((string_length str2 :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length str1 :: int)) \<longrightarrow>
      (i <= (string_length str2 :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k (c_string str1 :: (int list)) (0::int) :: int) = (Znth k (c_string str2 :: (int list)) (0::int) :: int)))) \<longrightarrow>
      (strncmp_result str1 str2 n (0::int))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["strncmp_result", "strcmp_result", "Znth", "INT_MAX", "Stdlib_StringLib.valid_string", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + strcmp_goal_Operations  + string_strategy_goal.string_Strategy_Correct 
+
  assumes proof_of_strcmp_safety_wit_1: "strcmp_safety_wit_1"
  and proof_of_strcmp_safety_wit_2: "strcmp_safety_wit_2"
  and proof_of_strcmp_safety_wit_3: "strcmp_safety_wit_3"
  and proof_of_strcmp_safety_wit_4: "strcmp_safety_wit_4"
  and proof_of_strcmp_safety_wit_5: "strcmp_safety_wit_5"
  and proof_of_strcmp_safety_wit_6: "strcmp_safety_wit_6"
  and proof_of_strcmp_entail_wit_1: "strcmp_entail_wit_1"
  and proof_of_strcmp_entail_wit_2: "strcmp_entail_wit_2"
  and proof_of_strcmp_return_wit_1: "strcmp_return_wit_1"
  and proof_of_strcmp_return_wit_2: "strcmp_return_wit_2"
  and proof_of_strncmp_safety_wit_1: "strncmp_safety_wit_1"
  and proof_of_strncmp_safety_wit_2: "strncmp_safety_wit_2"
  and proof_of_strncmp_safety_wit_3: "strncmp_safety_wit_3"
  and proof_of_strncmp_safety_wit_4: "strncmp_safety_wit_4"
  and proof_of_strncmp_safety_wit_5: "strncmp_safety_wit_5"
  and proof_of_strncmp_safety_wit_6: "strncmp_safety_wit_6"
  and proof_of_strncmp_safety_wit_7: "strncmp_safety_wit_7"
  and proof_of_strncmp_safety_wit_8: "strncmp_safety_wit_8"
  and proof_of_strncmp_safety_wit_9: "strncmp_safety_wit_9"
  and proof_of_strncmp_safety_wit_10: "strncmp_safety_wit_10"
  and proof_of_strncmp_entail_wit_1: "strncmp_entail_wit_1"
  and proof_of_strncmp_entail_wit_2: "strncmp_entail_wit_2"
  and proof_of_strncmp_return_wit_1: "strncmp_return_wit_1"
  and proof_of_strncmp_return_wit_2: "strncmp_return_wit_2"
  and proof_of_strncmp_return_wit_3: "strncmp_return_wit_3"

end
