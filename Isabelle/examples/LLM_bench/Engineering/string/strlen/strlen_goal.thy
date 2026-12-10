theory strlen_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_string.Stdlib_StringLib" "Strategy_string.string_strategy_goal"
begin

named_theorems strlen_goal_vc_proofs "Primary VC proofs"

locale strlen_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

abbreviation strlen_safety_wit_1 :: "bool" where
  "strlen_safety_wit_1 \<equiv>
    (\<forall> (str::(int list)) (s::int).
      ((valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (&(''s'') # PTR |-> s)
  ** (store_string s str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strlen_safety_wit_2 :: "bool" where
  "strlen_safety_wit_2 \<equiv>
    (\<forall> (str::(int list)) (s::int) (i::int).
      ((valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s'') # PTR |-> s)
  ** (store_string s str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strlen_safety_wit_3 :: "bool" where
  "strlen_safety_wit_3 \<equiv>
    (\<forall> (str::(int list)) (s::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s'') # PTR |-> s)
  ** (store_string s str)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation strlen_safety_wit_4 :: "bool" where
  "strlen_safety_wit_4 \<equiv>
    (\<forall> (str::(int list)) (s::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (&(''i'') # INT |-> i)
  ** (&(''s'') # PTR |-> s)
  ** (store_string s str)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation strlen_entail_wit_1 :: "bool" where
  "strlen_entail_wit_1 \<equiv>
    (
(\<forall> (str::(int list)) (s::int).
      ((valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      ((  (store_string s str)) |-- (  \<lceil>(valid_string str)\<rceil>\<^sub>p &&
  \<lceil>((string_length str :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p
  &&  (store_string s str)))))) \<or>
(
(\<forall> (str::(int list)).
      ((valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id560::int. (((0 <= k_id560) & (k_id560 < 0)) \<longrightarrow> ((Znth k_id560 str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strlen_entail_wit_1_split_goal_1 :: "bool" where
  "strlen_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (str::(int list)).
      ((valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0)))))"

abbreviation strlen_entail_wit_1_split_goal_2 :: "bool" where
  "strlen_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (str::(int list)).
      ((valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= (string_length str :: int))))"

abbreviation strlen_entail_wit_2 :: "bool" where
  "strlen_entail_wit_2 \<equiv>
    (
(\<forall> (str::(int list)) (s::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (store_string s str)) |-- (  \<lceil>(valid_string str)\<rceil>\<^sub>p &&
  \<lceil>((string_length str :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id563::int. (((0 <= k_id563) & (k_id563 < (i + 1))) \<longrightarrow> ((Znth k_id563 str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p
  &&  (store_string s str)))))) \<or>
(
(\<forall> (str::(int list)) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k_id564::int. (((0 <= k_id564) & (k_id564 < i)) \<longrightarrow> ((Znth k_id564 str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id565::int. (((0 <= k_id565) & (k_id565 < (i + 1))) \<longrightarrow> ((Znth k_id565 str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strlen_entail_wit_2_split_goal_1 :: "bool" where
  "strlen_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (str::(int list)) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      (\<forall> k_id567::int. (((0 <= k_id567) & (k_id567 < (i + 1))) \<longrightarrow> ((Znth k_id567 str (0::int) :: int) ~= 0)))))"

abbreviation strlen_entail_wit_2_split_goal_2 :: "bool" where
  "strlen_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (str::(int list)) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((i + 1) <= (string_length str :: int))))"

abbreviation strlen_return_wit_1 :: "bool" where
  "strlen_return_wit_1 \<equiv>
    (
(\<forall> (str::(int list)) (s::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (store_string s str)) |-- (  \<lceil>(i = (string_length str :: int))\<rceil>\<^sub>p
  &&  (store_string s str)))))) \<or>
(
(\<forall> (str::(int list)) (i::int).
      (((Znth i (c_string str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k_id570::int. (((0 <= k_id570) & (k_id570 < i)) \<longrightarrow> ((Znth k_id570 str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(i = (string_length str :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strlen_return_wit_1_split_goal_1 :: "bool" where
  "strlen_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (str::(int list)) (i::int).
      (((Znth i (c_string str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= 0))) \<longrightarrow>
      (i = (string_length str :: int))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Znth", "INT_MAX", "Stdlib_StringLib.valid_string", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + strlen_goal_Operations  + string_strategy_goal.string_Strategy_Correct 
+
  assumes proof_of_strlen_safety_wit_1: "strlen_safety_wit_1"
  and proof_of_strlen_safety_wit_2: "strlen_safety_wit_2"
  and proof_of_strlen_safety_wit_3: "strlen_safety_wit_3"
  and proof_of_strlen_safety_wit_4: "strlen_safety_wit_4"
  and proof_of_strlen_entail_wit_1: "strlen_entail_wit_1"
  and proof_of_strlen_entail_wit_2: "strlen_entail_wit_2"
  and proof_of_strlen_return_wit_1: "strlen_return_wit_1"

end
