theory P023_765B_code_obfuscation_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P023_765B_code_obfuscation_lib"
begin

named_theorems P023_765B_code_obfuscation_goal_vc_proofs "Primary VC proofs"

locale P023_765B_code_obfuscation_goal_Operations = QCP32BE_Operations 
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (text::(int list)) (s::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      ((  (undef_store_char &(''next''))
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(97 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 97)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (text::(int list)) (s::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      ((  (&(''i'') # INT |->_)
  ** (store_char &(''next'') 97)
  ** (&(''s'') # PTR |-> s)
  ** (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) > next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''i'') # INT |-> i)
  ** (store_char &(''next'') next)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''i'') # INT |-> i)
  ** (store_char &(''next'') next)) |-- (  \<lceil>(122 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 122)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''i'') # INT |-> i)
  ** (store_char &(''next'') next)) |-- (  \<lceil>((next + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (next + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''i'') # INT |-> i)
  ** (store_char &(''next'') next)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''i'') # INT |-> i)
  ** (store_char &(''next'') (next + 1))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''i'') # INT |-> i)
  ** (store_char &(''next'') (next + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''i'') # INT |-> i)
  ** (store_char &(''next'') next)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''i'') # INT |-> i)
  ** (store_char &(''next'') next)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next >= 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''i'') # INT |-> i)
  ** (store_char &(''next'') next)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next >= 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (&(''i'') # INT |-> i)
  ** (store_char &(''next'') next)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))
  ** (&(''s'') # PTR |-> s)
  ** (store_char &(''next'') next)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (text::(int list)) (s::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 500)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((97::int) <= 97)\<rceil>\<^sub>p &&
  \<lceil>((97::int) <= 122)\<rceil>\<^sub>p &&
  \<lceil>(ObfuscationPrefixState text (0::int) (97::int))\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> i_id417::int. (((0 <= i_id417) & (i_id417 < (Zlength text))) \<longrightarrow> ((97 <= (Znth i_id417 text 0)) & ((Znth i_id417 text 0) <= 122)))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ObfuscationPrefixState text (0::int) (97::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (text::(int list)).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength text))) \<longrightarrow> ((97 <= (Znth i text 0)) & ((Znth i text 0) <= 122)))) \<longrightarrow>
      (ObfuscationPrefixState text (0::int) (97::int))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 500)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id420::int. (((0 <= k_id420) & (k_id420 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id420 text 0)) & ((Znth k_id420 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(97 <= (next + 1))\<rceil>\<^sub>p &&
  \<lceil>((next + 1) <= 122)\<rceil>\<^sub>p &&
  \<lceil>(ObfuscationPrefixState text (i + 1) (next + 1))\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k_id421::int. (((0 <= k_id421) & (k_id421 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id421 text 0)) & ((Znth k_id421 text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ObfuscationPrefixState text (i + 1) (next + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_1_split_goal_1 :: "bool" where
  "solver_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (ObfuscationPrefixState text (i + 1) (next + 1))))"

abbreviation solver_entail_wit_2_1_split_goal_2 :: "bool" where
  "solver_entail_wit_2_1_split_goal_2 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      ((next < 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((i + 1) <= (Zlength text))))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 500)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id425::int. (((0 <= k_id425) & (k_id425 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id425 text 0)) & ((Znth k_id425 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(97 <= next)\<rceil>\<^sub>p &&
  \<lceil>(next <= 122)\<rceil>\<^sub>p &&
  \<lceil>(ObfuscationPrefixState text (i + 1) next)\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k_id426::int. (((0 <= k_id426) & (k_id426 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id426 text 0)) & ((Znth k_id426 text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ObfuscationPrefixState text (i + 1) next)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_2_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (ObfuscationPrefixState text (i + 1) next)))"

abbreviation solver_entail_wit_2_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_2_split_goal_2 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((i + 1) <= (Zlength text))))"

abbreviation solver_entail_wit_2_3 :: "bool" where
  "solver_entail_wit_2_3 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((next >= 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 500)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id430::int. (((0 <= k_id430) & (k_id430 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id430 text 0)) & ((Znth k_id430 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(97 <= next)\<rceil>\<^sub>p &&
  \<lceil>(next <= 122)\<rceil>\<^sub>p &&
  \<lceil>(ObfuscationPrefixState text (i + 1) next)\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (i::int) (next::int).
      ((next >= 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k_id431::int. (((0 <= k_id431) & (k_id431 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id431 text 0)) & ((Znth k_id431 text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ObfuscationPrefixState text (i + 1) next)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (Zlength text))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_2_3_split_goal_1 :: "bool" where
  "solver_entail_wit_2_3_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      ((next >= 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (ObfuscationPrefixState text (i + 1) next)))"

abbreviation solver_entail_wit_2_3_split_goal_2 :: "bool" where
  "solver_entail_wit_2_3_split_goal_2 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      ((next >= 122) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((i + 1) <= (Zlength text))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(Spec text (1::int))\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (i::int) (next::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k_id435::int. (((0 <= k_id435) & (k_id435 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id435 text 0)) & ((Znth k_id435 text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec text (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) = 0) \<longrightarrow>
      (Spec text (1::int))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) > next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(Spec text (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))) \<or>
(
(\<forall> (text::(int list)) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) > next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k_id438::int. (((0 <= k_id438) & (k_id438 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id438 text 0)) & ((Znth k_id438 text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec text (0::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (text::(int list)) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) > next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      (Spec text (0::int))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 500)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id441::int. (((0 <= k_id441) & (k_id441 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id441 text 0)) & ((Znth k_id441 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(97 <= next)\<rceil>\<^sub>p &&
  \<lceil>(next <= 122)\<rceil>\<^sub>p &&
  \<lceil>(ObfuscationPrefixState text i next)\<rceil>\<^sub>p
  &&  (store_char (s + (i * sizeof(CHAR))) (Znth i (text @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      ((1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 500)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id443::int. (((0 <= k_id443) & (k_id443 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id443 text 0)) & ((Znth k_id443 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(97 <= next)\<rceil>\<^sub>p &&
  \<lceil>(next <= 122)\<rceil>\<^sub>p &&
  \<lceil>(ObfuscationPrefixState text i next)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0)\<rceil>\<^sub>p
  &&  (store_char (s + (i * sizeof(CHAR))) (Znth i (text @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (text::(int list)) (s::int) (i::int) (next::int).
      (((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next) \<longrightarrow>
      (1 <= (Zlength text)) \<longrightarrow>
      ((Zlength text) <= 500) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < (Zlength text))) \<longrightarrow> ((97 <= (Znth k text 0)) & ((Znth k text 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (Zlength text)) \<longrightarrow>
      (97 <= next) \<longrightarrow>
      (next <= 122) \<longrightarrow>
      (ObfuscationPrefixState text i next) \<longrightarrow>
      ((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0) \<longrightarrow>
      ((  (CharArray.full s ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((Znth i (text @ ((0::int) # ([] :: int list))) 0) <= next)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>((Zlength text) <= 500)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id445::int. (((0 <= k_id445) & (k_id445 < (Zlength text))) \<longrightarrow> ((97 <= (Znth k_id445 text 0)) & ((Znth k_id445 text 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (Zlength text))\<rceil>\<^sub>p &&
  \<lceil>(97 <= next)\<rceil>\<^sub>p &&
  \<lceil>(next <= 122)\<rceil>\<^sub>p &&
  \<lceil>(ObfuscationPrefixState text i next)\<rceil>\<^sub>p &&
  \<lceil>((Znth i (text @ ((0::int) # ([] :: int list))) 0) ~= 0)\<rceil>\<^sub>p
  &&  (store_char (s + (i * sizeof(CHAR))) (Znth i (text @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) ((Zlength text) + 1) (text @ ((0::int) # ([] :: int list))))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "Spec", "ObfuscationPrefixState", "CharArray.full", "Zlength"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P023_765B_code_obfuscation_goal_Operations 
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
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_entail_wit_2_3: "solver_entail_wit_2_3"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"

end
