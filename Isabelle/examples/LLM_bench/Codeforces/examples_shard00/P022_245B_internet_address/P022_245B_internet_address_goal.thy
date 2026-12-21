theory P022_245B_internet_address_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_string.Stdlib_StringLib" "P022_245B_internet_address_lib" "Strategy_string.string_strategy_goal" "P022_245B_internet_address_c_program"
begin

named_theorems P022_245B_internet_address_goal_vc_proofs "Primary VC proofs"

locale P022_245B_internet_address_goal_Operations = QCP32BE_Operations  + CEnv P022_245B_internet_address_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> P022_245B_internet_address_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) = 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''k'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> (-1))
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> 4)
  ** (store_string s plain)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) ~= 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''k'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> (-1))
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> 3)
  ** (store_string s plain)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) = 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''ru'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> 4)
  ** (store_string s plain)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((1::int) ~= (INT_MIN))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) = 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''ru'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> 4)
  ** (store_string s plain)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) ~= 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''ru'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> 3)
  ** (store_string s plain)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((1::int) ~= (INT_MIN))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) ~= 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''ru'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> 3)
  ** (store_string s plain)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      ((retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # INT |->_)
  ** (store_string s plain)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      ((retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # INT |->_)
  ** (store_string s plain)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(104 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 104)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) = 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # INT |->_)
  ** (store_string s plain)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(4 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 4)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) ~= 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # INT |->_)
  ** (store_string s plain)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(3 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 3)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) = 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> (-1))
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> 4)
  ** (store_string s plain)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((4 + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (4 + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) = 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> (-1))
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> 4)
  ** (store_string s plain)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) ~= 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> (-1))
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> 3)
  ** (store_string s plain)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((3 + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (3 + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) ~= 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> 0)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> (-1))
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> 3)
  ** (store_string s plain)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_15 :: "bool" where
  "solver_safety_wit_15 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16 :: "bool" where
  "solver_safety_wit_16 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_17 :: "bool" where
  "solver_safety_wit_17 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_18 :: "bool" where
  "solver_safety_wit_18 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_19 :: "bool" where
  "solver_safety_wit_19 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((i + 1) >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_20 :: "bool" where
  "solver_safety_wit_20 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((i + 1) >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_21 :: "bool" where
  "solver_safety_wit_21 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(114 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 114)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_22 :: "bool" where
  "solver_safety_wit_22 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(114 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 114)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_23 :: "bool" where
  "solver_safety_wit_23 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_24 :: "bool" where
  "solver_safety_wit_24 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_25 :: "bool" where
  "solver_safety_wit_25 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_26 :: "bool" where
  "solver_safety_wit_26 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_27 :: "bool" where
  "solver_safety_wit_27 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(117 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 117)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_28 :: "bool" where
  "solver_safety_wit_28 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(117 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 117)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_29 :: "bool" where
  "solver_safety_wit_29 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) ~= 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_30 :: "bool" where
  "solver_safety_wit_30 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) ~= 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_31 :: "bool" where
  "solver_safety_wit_31 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) ~= 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_32 :: "bool" where
  "solver_safety_wit_32 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) ~= 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_33 :: "bool" where
  "solver_safety_wit_33 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) ~= 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_34 :: "bool" where
  "solver_safety_wit_34 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) ~= 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_35 :: "bool" where
  "solver_safety_wit_35 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) ~= 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_36 :: "bool" where
  "solver_safety_wit_36 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) ~= 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_37 :: "bool" where
  "solver_safety_wit_37 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_38 :: "bool" where
  "solver_safety_wit_38 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_39 :: "bool" where
  "solver_safety_wit_39 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_40 :: "bool" where
  "solver_safety_wit_40 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_41 :: "bool" where
  "solver_safety_wit_41 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_42 :: "bool" where
  "solver_safety_wit_42 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_43 :: "bool" where
  "solver_safety_wit_43 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_44 :: "bool" where
  "solver_safety_wit_44 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_45 :: "bool" where
  "solver_safety_wit_45 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_46 :: "bool" where
  "solver_safety_wit_46 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_47 :: "bool" where
  "solver_safety_wit_47 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) i plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(58 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 58)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_48 :: "bool" where
  "solver_safety_wit_48 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) i plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(58 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 58)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_49 :: "bool" where
  "solver_safety_wit_49 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_50 :: "bool" where
  "solver_safety_wit_50 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_51 :: "bool" where
  "solver_safety_wit_51 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_52 :: "bool" where
  "solver_safety_wit_52 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_53 :: "bool" where
  "solver_safety_wit_53 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(47 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 47)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_54 :: "bool" where
  "solver_safety_wit_54 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(47 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 47)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_55 :: "bool" where
  "solver_safety_wit_55 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) (((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(((k + 1) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((k + 1) + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_56 :: "bool" where
  "solver_safety_wit_56 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) (((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_57 :: "bool" where
  "solver_safety_wit_57 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) (((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(((k + 1) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((k + 1) + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_58 :: "bool" where
  "solver_safety_wit_58 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) (((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_59 :: "bool" where
  "solver_safety_wit_59 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) (((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> ((k + 1) + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(47 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 47)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_60 :: "bool" where
  "solver_safety_wit_60 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) (((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> ((k + 1) + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(47 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 47)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_61 :: "bool" where
  "solver_safety_wit_61 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (((k + 1) + 1) + 1) ((((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> ((k + 1) + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((((k + 1) + 1) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((k + 1) + 1) + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_62 :: "bool" where
  "solver_safety_wit_62 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (((k + 1) + 1) + 1) ((((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> ((k + 1) + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_63 :: "bool" where
  "solver_safety_wit_63 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (((k + 1) + 1) + 1) ((((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> ((k + 1) + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((((k + 1) + 1) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((k + 1) + 1) + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_64 :: "bool" where
  "solver_safety_wit_64 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (((k + 1) + 1) + 1) ((((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> ((k + 1) + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_65 :: "bool" where
  "solver_safety_wit_65 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_66 :: "bool" where
  "solver_safety_wit_66 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_67 :: "bool" where
  "solver_safety_wit_67 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_68 :: "bool" where
  "solver_safety_wit_68 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_69 :: "bool" where
  "solver_safety_wit_69 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_70 :: "bool" where
  "solver_safety_wit_70 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_71 :: "bool" where
  "solver_safety_wit_71 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_72 :: "bool" where
  "solver_safety_wit_72 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_73 :: "bool" where
  "solver_safety_wit_73 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(46 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 46)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_74 :: "bool" where
  "solver_safety_wit_74 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(46 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 46)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_75 :: "bool" where
  "solver_safety_wit_75 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_76 :: "bool" where
  "solver_safety_wit_76 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_77 :: "bool" where
  "solver_safety_wit_77 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_78 :: "bool" where
  "solver_safety_wit_78 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_79 :: "bool" where
  "solver_safety_wit_79 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(114 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 114)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_80 :: "bool" where
  "solver_safety_wit_80 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(114 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 114)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_81 :: "bool" where
  "solver_safety_wit_81 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) ((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(((k + 1) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((k + 1) + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_82 :: "bool" where
  "solver_safety_wit_82 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) ((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_83 :: "bool" where
  "solver_safety_wit_83 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) ((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(((k + 1) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((k + 1) + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_84 :: "bool" where
  "solver_safety_wit_84 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) ((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_85 :: "bool" where
  "solver_safety_wit_85 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) ((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> ((k + 1) + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(117 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 117)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_86 :: "bool" where
  "solver_safety_wit_86 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) ((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> ((k + 1) + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(117 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 117)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_87 :: "bool" where
  "solver_safety_wit_87 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (((k + 1) + 1) + 1) (((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))) @ ((117::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> ((k + 1) + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((((k + 1) + 1) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((k + 1) + 1) + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_88 :: "bool" where
  "solver_safety_wit_88 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (((k + 1) + 1) + 1) (((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))) @ ((117::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> ((k + 1) + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_89 :: "bool" where
  "solver_safety_wit_89 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (((k + 1) + 1) + 1) (((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))) @ ((117::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> ((k + 1) + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((((k + 1) + 1) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (((k + 1) + 1) + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_90 :: "bool" where
  "solver_safety_wit_90 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (((k + 1) + 1) + 1) (((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))) @ ((117::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> ((k + 1) + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_91 :: "bool" where
  "solver_safety_wit_91 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>((ru + 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ru + 2))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_92 :: "bool" where
  "solver_safety_wit_92 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>((ru + 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ru + 2))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_93 :: "bool" where
  "solver_safety_wit_93 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_94 :: "bool" where
  "solver_safety_wit_94 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_95 :: "bool" where
  "solver_safety_wit_95 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(47 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 47)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_96 :: "bool" where
  "solver_safety_wit_96 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(47 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 47)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_97 :: "bool" where
  "solver_safety_wit_97 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_98 :: "bool" where
  "solver_safety_wit_98 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_99 :: "bool" where
  "solver_safety_wit_99 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_100 :: "bool" where
  "solver_safety_wit_100 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_101 :: "bool" where
  "solver_safety_wit_101 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((ru + 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ru + 2))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_102 :: "bool" where
  "solver_safety_wit_102 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_103 :: "bool" where
  "solver_safety_wit_103 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((ru + 2) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (ru + 2))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_104 :: "bool" where
  "solver_safety_wit_104 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_105 :: "bool" where
  "solver_safety_wit_105 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_106 :: "bool" where
  "solver_safety_wit_106 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_107 :: "bool" where
  "solver_safety_wit_107 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_108 :: "bool" where
  "solver_safety_wit_108 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_109 :: "bool" where
  "solver_safety_wit_109 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_110 :: "bool" where
  "solver_safety_wit_110 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_111 :: "bool" where
  "solver_safety_wit_111 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_112 :: "bool" where
  "solver_safety_wit_112 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_113 :: "bool" where
  "solver_safety_wit_113 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (address::(int list)) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      (Spec plain address) \<longrightarrow>
      (k = (Zlength address)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < 72) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k address)
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_114 :: "bool" where
  "solver_safety_wit_114 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (address::(int list)) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      (Spec plain address) \<longrightarrow>
      (k = (Zlength address)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < 72) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''p'') # INT |-> p)
  ** ((cenv_variable_address qcp_selected_env ''ru'') # INT |-> ru)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k address)
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int).
      ((1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength plain))) \<longrightarrow> ((97 <= (Znth i plain 0)) & ((Znth i plain 0) <= 122)))) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      ((  (CharArray.full s ((Zlength plain) + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(1 <= (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>((Zlength plain) <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(valid_string plain)\<rceil>\<^sub>p &&
  \<lceil>((string_length plain :: int) = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>((string_length plain :: int) < INT_MAX)\<rceil>\<^sub>p
  &&  (store_string s plain)
  ** (CharArray.undef_full out (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (s::int).
      ((1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (\<forall> i_id814::int. (((0 <= i_id814) & (i_id814 < (Zlength plain))) \<longrightarrow> ((97 <= (Znth i_id814 plain 0)) & ((Znth i_id814 plain 0) <= 122)))) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      ((  (CharArray.full s ((Zlength plain) + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((string_length plain :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length plain :: int) = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(valid_string plain)\<rceil>\<^sub>p
  &&  (CharArray.full s ((string_length plain :: int) + 1) (c_string plain :: (int list))))))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (s::int).
      ((1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength plain))) \<longrightarrow> ((97 <= (Znth i plain 0)) & ((Znth i plain 0) <= 122)))) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      ((  (CharArray.full s ((Zlength plain) + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((string_length plain :: int) < INT_MAX)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1_split_goal_2 :: "bool" where
  "solver_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (plain::(int list)) (s::int).
      ((1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength plain))) \<longrightarrow> ((97 <= (Znth i plain 0)) & ((Znth i plain 0) <= 122)))) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      ((  (CharArray.full s ((Zlength plain) + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((string_length plain :: int) = (Zlength plain))\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1_split_goal_3 :: "bool" where
  "solver_entail_wit_1_split_goal_3 \<equiv>
    (\<forall> (plain::(int list)) (s::int).
      ((1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength plain))) \<longrightarrow> ((97 <= (Znth i plain 0)) & ((Znth i plain 0) <= 122)))) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      ((  (CharArray.full s ((Zlength plain) + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(valid_string plain)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1_split_goal_spatial :: "bool" where
  "solver_entail_wit_1_split_goal_spatial \<equiv>
    (\<forall> (plain::(int list)) (s::int).
      ((1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength plain))) \<longrightarrow> ((97 <= (Znth i plain 0)) & ((Znth i plain 0) <= 122)))) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      ((  (CharArray.full s ((Zlength plain) + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  (CharArray.full s ((string_length plain :: int) + 1) (c_string plain :: (int list)))))))"

abbreviation solver_entail_wit_2_1 :: "bool" where
  "solver_entail_wit_2_1 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) = 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  (store_string s plain)
  ** (CharArray.undef_full out (72::int))) |-- (  EX marker::int.
  \<lceil>(retval = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= retval)\<rceil>\<^sub>p &&
  \<lceil>(retval <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>((4::int) = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) (4::int) plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>(((4::int) + 1) <= (4 + 1))\<rceil>\<^sub>p &&
  \<lceil>((4 + 1) <= marker)\<rceil>\<^sub>p &&
  \<lceil>((marker + 1) < retval)\<rceil>\<^sub>p &&
  \<lceil>((Znth marker plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((-(1::int)) = (-1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) = 0)\<rceil>\<^sub>p
  &&  (CharArray.full s (retval + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (s::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) = 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  (CharArray.full s ((string_length plain :: int) + 1) (c_string plain :: (int list)))) |-- (  EX marker::int.
  \<lceil>(retval = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= retval)\<rceil>\<^sub>p &&
  \<lceil>(retval <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) (4::int) plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>(((4::int) + 1) <= (4 + 1))\<rceil>\<^sub>p &&
  \<lceil>((4 + 1) <= marker)\<rceil>\<^sub>p &&
  \<lceil>((marker + 1) < retval)\<rceil>\<^sub>p &&
  \<lceil>((Znth marker plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker + 1) plain 0) = 117)\<rceil>\<^sub>p
  &&  (CharArray.full s (retval + 1) (plain @ ((0::int) # ([] :: int list)))))))))"

abbreviation solver_entail_wit_2_2 :: "bool" where
  "solver_entail_wit_2_2 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) ~= 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  (store_string s plain)
  ** (CharArray.undef_full out (72::int))) |-- (  EX marker::int.
  \<lceil>(retval = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= retval)\<rceil>\<^sub>p &&
  \<lceil>(retval <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>((3::int) = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) (3::int) plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>(((3::int) + 1) <= (3 + 1))\<rceil>\<^sub>p &&
  \<lceil>((3 + 1) <= marker)\<rceil>\<^sub>p &&
  \<lceil>((marker + 1) < retval)\<rceil>\<^sub>p &&
  \<lceil>((Znth marker plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((-(1::int)) = (-1))\<rceil>\<^sub>p &&
  \<lceil>((0::int) = 0)\<rceil>\<^sub>p
  &&  (CharArray.full s (retval + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (s::int) (retval::int).
      (((Znth 0 (c_string plain :: (int list)) 0) ~= 104) \<longrightarrow>
      (retval = (string_length plain :: int)) \<longrightarrow>
      (1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  (CharArray.full s ((string_length plain :: int) + 1) (c_string plain :: (int list)))) |-- (  EX marker::int.
  \<lceil>(retval = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= retval)\<rceil>\<^sub>p &&
  \<lceil>(retval <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) (3::int) plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>(((3::int) + 1) <= (3 + 1))\<rceil>\<^sub>p &&
  \<lceil>((3 + 1) <= marker)\<rceil>\<^sub>p &&
  \<lceil>((marker + 1) < retval)\<rceil>\<^sub>p &&
  \<lceil>((Znth marker plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker + 1) plain 0) = 117)\<rceil>\<^sub>p
  &&  (CharArray.full s (retval + 1) (plain @ ((0::int) # ([] :: int list)))))))))"

abbreviation solver_entail_wit_3_1 :: "bool" where
  "solver_entail_wit_3_1 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) = 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth i plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(k = 0)\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) = 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((Znth (i + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((Znth i plain 0) = 114)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_3_1_split_goal_1 :: "bool" where
  "solver_entail_wit_3_1_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) = 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((Znth (i + 1) plain 0) = 117)))"

abbreviation solver_entail_wit_3_1_split_goal_2 :: "bool" where
  "solver_entail_wit_3_1_split_goal_2 \<equiv>
    (\<forall> (plain::(int list)) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) = 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((Znth i plain 0) = 114)))"

abbreviation solver_entail_wit_3_2 :: "bool" where
  "solver_entail_wit_3_2 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) = 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth i plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(k = 0)\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) = 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((Znth (i + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((Znth i plain 0) = 114)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_3_2_split_goal_1 :: "bool" where
  "solver_entail_wit_3_2_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) = 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((Znth (i + 1) plain 0) = 117)))"

abbreviation solver_entail_wit_3_2_split_goal_2 :: "bool" where
  "solver_entail_wit_3_2_split_goal_2 \<equiv>
    (\<forall> (plain::(int list)) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) = 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((Znth i plain 0) = 114)))"

abbreviation solver_entail_wit_4_1 :: "bool" where
  "solver_entail_wit_4_1 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) ~= 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  EX marker_2::int.
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= marker_2)\<rceil>\<^sub>p &&
  \<lceil>((marker_2 + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth marker_2 plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker_2 + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(ru = (-1))\<rceil>\<^sub>p &&
  \<lceil>(k = 0)\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) ~= 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  EX marker_2::int.
  \<lceil>((4 + 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= marker_2)\<rceil>\<^sub>p &&
  \<lceil>((marker_2 + 1) < (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>((Znth marker_2 plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker_2 + 1) plain 0) = 117)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_2 :: "bool" where
  "solver_entail_wit_4_2 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) ~= 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  EX marker_2::int.
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= marker_2)\<rceil>\<^sub>p &&
  \<lceil>((marker_2 + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth marker_2 plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker_2 + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(ru = (-1))\<rceil>\<^sub>p &&
  \<lceil>(k = 0)\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) ~= 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  EX marker_2::int.
  \<lceil>((3 + 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= marker_2)\<rceil>\<^sub>p &&
  \<lceil>((marker_2 + 1) < (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>((Znth marker_2 plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker_2 + 1) plain 0) = 117)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_3 :: "bool" where
  "solver_entail_wit_4_3 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) ~= 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  EX marker_2::int.
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= marker_2)\<rceil>\<^sub>p &&
  \<lceil>((marker_2 + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth marker_2 plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker_2 + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(ru = (-1))\<rceil>\<^sub>p &&
  \<lceil>(k = 0)\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) ~= 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  EX marker_2::int.
  \<lceil>((3 + 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= marker_2)\<rceil>\<^sub>p &&
  \<lceil>((marker_2 + 1) < (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>((Znth marker_2 plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker_2 + 1) plain 0) = 117)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_4 :: "bool" where
  "solver_entail_wit_4_4 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) ~= 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  EX marker_2::int.
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= marker_2)\<rceil>\<^sub>p &&
  \<lceil>((marker_2 + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth marker_2 plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker_2 + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(ru = (-1))\<rceil>\<^sub>p &&
  \<lceil>(k = 0)\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0) ~= 117) \<longrightarrow>
      ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  EX marker_2::int.
  \<lceil>((4 + 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= marker_2)\<rceil>\<^sub>p &&
  \<lceil>((marker_2 + 1) < (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>((Znth marker_2 plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker_2 + 1) plain 0) = 117)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_5_1 :: "bool" where
  "solver_entail_wit_5_1 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= p)\<rceil>\<^sub>p &&
  \<lceil>(k = 0)\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) (0::int) plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (out::int) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.undef_full out (72::int))) |-- (  (CharArray.seg out (0::int) k (sublist (0::int) (0::int) plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int)))))))"

abbreviation solver_entail_wit_5_1_split_goal_spatial :: "bool" where
  "solver_entail_wit_5_1_split_goal_spatial \<equiv>
    (\<forall> (plain::(int list)) (out::int) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.undef_full out (72::int))) |-- (  (CharArray.seg out (0::int) k (sublist (0::int) (0::int) plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int))))))"

abbreviation solver_entail_wit_5_2 :: "bool" where
  "solver_entail_wit_5_2 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= p)\<rceil>\<^sub>p &&
  \<lceil>(k = 0)\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) (0::int) plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (out::int) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.undef_full out (72::int))) |-- (  (CharArray.seg out (0::int) k (sublist (0::int) (0::int) plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int)))))))"

abbreviation solver_entail_wit_5_2_split_goal_spatial :: "bool" where
  "solver_entail_wit_5_2_split_goal_spatial \<equiv>
    (\<forall> (plain::(int list)) (out::int) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.undef_full out (72::int))) |-- (  (CharArray.seg out (0::int) k (sublist (0::int) (0::int) plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int))))))"

abbreviation solver_entail_wit_6_1 :: "bool" where
  "solver_entail_wit_6_1 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= p)\<rceil>\<^sub>p &&
  \<lceil>((k + 1) = (i + 1))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) (k + 1) (sublist (0::int) (i + 1) plain :: (int list)))
  ** (CharArray.undef_seg out (k + 1) (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((sublist (0::int) i plain :: (int list)) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))) = (sublist (0::int) (i + 1) plain :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_6_1_split_goal_1 :: "bool" where
  "solver_entail_wit_6_1_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      (((sublist (0::int) i plain :: (int list)) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))) = (sublist (0::int) (i + 1) plain :: (int list)))))"

abbreviation solver_entail_wit_6_2 :: "bool" where
  "solver_entail_wit_6_2 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= p)\<rceil>\<^sub>p &&
  \<lceil>((k + 1) = (i + 1))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) (k + 1) (sublist (0::int) (i + 1) plain :: (int list)))
  ** (CharArray.undef_seg out (k + 1) (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((sublist (0::int) i plain :: (int list)) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))) = (sublist (0::int) (i + 1) plain :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_6_2_split_goal_1 :: "bool" where
  "solver_entail_wit_6_2_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      (((sublist (0::int) i plain :: (int list)) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))) = (sublist (0::int) (i + 1) plain :: (int list)))))"

abbreviation solver_entail_wit_7_1 :: "bool" where
  "solver_entail_wit_7_1 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (((k + 1) + 1) + 1) ((((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((((k + 1) + 1) + 1) = (p + 3))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) (((k + 1) + 1) + 1) ((sublist (0::int) p plain :: (int list)) @ ((58::int) # ((47::int) # ((47::int) # ([] :: int list))))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))) = ((sublist (0::int) (3::int) plain :: (int list)) @ ((58::int) # ((47::int) # ((47::int) # ([] :: int list))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_7_1_split_goal_1 :: "bool" where
  "solver_entail_wit_7_1_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      (((((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))) = ((sublist (0::int) (3::int) plain :: (int list)) @ ((58::int) # ((47::int) # ((47::int) # ([] :: int list))))))))"

abbreviation solver_entail_wit_7_2 :: "bool" where
  "solver_entail_wit_7_2 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (((k + 1) + 1) + 1) ((((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((((k + 1) + 1) + 1) = (p + 3))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) (((k + 1) + 1) + 1) ((sublist (0::int) p plain :: (int list)) @ ((58::int) # ((47::int) # ((47::int) # ([] :: int list))))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))) = ((sublist (0::int) (4::int) plain :: (int list)) @ ((58::int) # ((47::int) # ((47::int) # ([] :: int list))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_7_2_split_goal_1 :: "bool" where
  "solver_entail_wit_7_2_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      (((((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))) = ((sublist (0::int) (4::int) plain :: (int list)) @ ((58::int) # ((47::int) # ((47::int) # ([] :: int list))))))))"

abbreviation solver_entail_wit_8_1 :: "bool" where
  "solver_entail_wit_8_1 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (p + 3)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ ((58::int) # ((47::int) # ((47::int) # ([] :: int list))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(p <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= ru)\<rceil>\<^sub>p &&
  \<lceil>(k = (p + 3))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p p plain :: (int list)))))
  ** (CharArray.undef_seg out k (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (p + 3)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((sublist (0::int) (3::int) plain :: (int list)) @ ((58::int) # ((47::int) # ((47::int) # ([] :: int list))))) = ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (3::int) (3::int) plain :: (int list)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_8_1_split_goal_1 :: "bool" where
  "solver_entail_wit_8_1_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (p + 3)) \<longrightarrow>
      (((sublist (0::int) (3::int) plain :: (int list)) @ ((58::int) # ((47::int) # ((47::int) # ([] :: int list))))) = ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (3::int) (3::int) plain :: (int list)))))))"

abbreviation solver_entail_wit_8_2 :: "bool" where
  "solver_entail_wit_8_2 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (p + 3)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ ((58::int) # ((47::int) # ((47::int) # ([] :: int list))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(p <= p)\<rceil>\<^sub>p &&
  \<lceil>(p <= ru)\<rceil>\<^sub>p &&
  \<lceil>(k = (p + 3))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p p plain :: (int list)))))
  ** (CharArray.undef_seg out k (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (p + 3)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((sublist (0::int) (4::int) plain :: (int list)) @ ((58::int) # ((47::int) # ((47::int) # ([] :: int list))))) = ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (4::int) (4::int) plain :: (int list)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_8_2_split_goal_1 :: "bool" where
  "solver_entail_wit_8_2_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (p + 3)) \<longrightarrow>
      (((sublist (0::int) (4::int) plain :: (int list)) @ ((58::int) # ((47::int) # ((47::int) # ([] :: int list))))) = ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (4::int) (4::int) plain :: (int list)))))))"

abbreviation solver_entail_wit_9_1 :: "bool" where
  "solver_entail_wit_9_1 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(p <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((k + 1) = ((i + 1) + 3))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p (i + 1) plain :: (int list)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (3::int) i plain :: (int list)))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))) = ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (3::int) (i + 1) plain :: (int list)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_9_1_split_goal_1 :: "bool" where
  "solver_entail_wit_9_1_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (3::int) i plain :: (int list)))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))) = ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (3::int) (i + 1) plain :: (int list)))))))"

abbreviation solver_entail_wit_9_2 :: "bool" where
  "solver_entail_wit_9_2 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(p <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((k + 1) = ((i + 1) + 3))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p (i + 1) plain :: (int list)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (4::int) i plain :: (int list)))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))) = ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (4::int) (i + 1) plain :: (int list)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_9_2_split_goal_1 :: "bool" where
  "solver_entail_wit_9_2_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (4::int) i plain :: (int list)))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))) = ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (4::int) (i + 1) plain :: (int list)))))))"

abbreviation solver_entail_wit_10_1 :: "bool" where
  "solver_entail_wit_10_1 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (((k + 1) + 1) + 1) (((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))) @ ((117::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((((k + 1) + 1) + 1) = (ru + 6))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) (((k + 1) + 1) + 1) ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((((((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (3::int) i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))) @ ((117::int) # ([] :: int list))) = ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_10_1_split_goal_1 :: "bool" where
  "solver_entail_wit_10_1_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((((((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (3::int) i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))) @ ((117::int) # ([] :: int list))) = ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))))"

abbreviation solver_entail_wit_10_2 :: "bool" where
  "solver_entail_wit_10_2 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (((k + 1) + 1) + 1) (((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))) @ ((117::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((((k + 1) + 1) + 1) = (ru + 6))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) (((k + 1) + 1) + 1) ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((((((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (4::int) i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))) @ ((117::int) # ([] :: int list))) = ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_10_2_split_goal_1 :: "bool" where
  "solver_entail_wit_10_2_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((((((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist (4::int) i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))) @ ((117::int) # ([] :: int list))) = ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))))"

abbreviation solver_entail_wit_11_1 :: "bool" where
  "solver_entail_wit_11_1 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) <= (ru + 2))\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) <= n)\<rceil>\<^sub>p &&
  \<lceil>((k + 1) = ((ru + 2) + 5))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) (ru + 2) plain :: (int list))))))))
  ** (CharArray.undef_seg out (k + 1) (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))) @ ((47::int) # ([] :: int list))) = ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) (ru + 2) plain :: (int list))))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_11_1_split_goal_1 :: "bool" where
  "solver_entail_wit_11_1_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))) @ ((47::int) # ([] :: int list))) = ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) (ru + 2) plain :: (int list))))))))))"

abbreviation solver_entail_wit_11_2 :: "bool" where
  "solver_entail_wit_11_2 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) <= (ru + 2))\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) <= n)\<rceil>\<^sub>p &&
  \<lceil>((k + 1) = ((ru + 2) + 5))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) (ru + 2) plain :: (int list))))))))
  ** (CharArray.undef_seg out (k + 1) (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))) @ ((47::int) # ([] :: int list))) = ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) (ru + 2) plain :: (int list))))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_11_2_split_goal_1 :: "bool" where
  "solver_entail_wit_11_2_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))) @ ((47::int) # ([] :: int list))) = ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) (ru + 2) plain :: (int list))))))))))"

abbreviation solver_entail_wit_12_1 :: "bool" where
  "solver_entail_wit_12_1 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((k + 1) = ((i + 1) + 5))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) (i + 1) plain :: (int list))))))))
  ** (CharArray.undef_seg out (k + 1) (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))) = ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) (i + 1) plain :: (int list))))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_12_1_split_goal_1 :: "bool" where
  "solver_entail_wit_12_1_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))) = ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) (i + 1) plain :: (int list))))))))))"

abbreviation solver_entail_wit_12_2 :: "bool" where
  "solver_entail_wit_12_2 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((k + 1) = ((i + 1) + 5))\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) (i + 1) plain :: (int list))))))))
  ** (CharArray.undef_seg out (k + 1) (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))) = ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) (i + 1) plain :: (int list))))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_12_2_split_goal_1 :: "bool" where
  "solver_entail_wit_12_2_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))) @ ((Znth i (plain @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))) = ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) (i + 1) plain :: (int list))))))))))"

abbreviation solver_entail_wit_13_1 :: "bool" where
  "solver_entail_wit_13_1 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  EX address::(int list).
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(Spec plain address)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength address))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < 72)\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k address)
  ** (CharArray.undef_seg out k (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((i + 5) = (Zlength ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list)))))))))\<rceil>\<^sub>p &&
  \<lceil>(Spec plain ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_13_1_split_goal_1 :: "bool" where
  "solver_entail_wit_13_1_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((i + 5) = (Zlength ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list)))))))))))"

abbreviation solver_entail_wit_13_1_split_goal_2 :: "bool" where
  "solver_entail_wit_13_1_split_goal_2 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      (Spec plain ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))))))"

abbreviation solver_entail_wit_13_2 :: "bool" where
  "solver_entail_wit_13_2 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  EX address::(int list).
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(Spec plain address)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength address))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < 72)\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k address)
  ** (CharArray.undef_seg out k (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((i + 5) = (Zlength ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list)))))))))\<rceil>\<^sub>p &&
  \<lceil>(Spec plain ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_13_2_split_goal_1 :: "bool" where
  "solver_entail_wit_13_2_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((i + 5) = (Zlength ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list)))))))))))"

abbreviation solver_entail_wit_13_2_split_goal_2 :: "bool" where
  "solver_entail_wit_13_2_split_goal_2 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      (Spec plain ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))))))"

abbreviation solver_entail_wit_13_3 :: "bool" where
  "solver_entail_wit_13_3 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  EX address::(int list).
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(Spec plain address)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength address))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < 72)\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k address)
  ** (CharArray.undef_seg out k (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ru + 6) = (Zlength ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list)))))))))\<rceil>\<^sub>p &&
  \<lceil>(Spec plain ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_13_3_split_goal_1 :: "bool" where
  "solver_entail_wit_13_3_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((ru + 6) = (Zlength ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list)))))))))))"

abbreviation solver_entail_wit_13_3_split_goal_2 :: "bool" where
  "solver_entail_wit_13_3_split_goal_2 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      (Spec plain ((sublist (0::int) (3::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (3::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))))"

abbreviation solver_entail_wit_13_4 :: "bool" where
  "solver_entail_wit_13_4 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  EX address::(int list).
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(Spec plain address)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength address))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < 72)\<rceil>\<^sub>p
  &&  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k address)
  ** (CharArray.undef_seg out k (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((ru + 6) = (Zlength ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list)))))))))\<rceil>\<^sub>p &&
  \<lceil>(Spec plain ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_13_4_split_goal_1 :: "bool" where
  "solver_entail_wit_13_4_split_goal_1 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((ru + 6) = (Zlength ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list)))))))))))"

abbreviation solver_entail_wit_13_4_split_goal_2 :: "bool" where
  "solver_entail_wit_13_4_split_goal_2 \<equiv>
    (\<forall> (plain::(int list)) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) >= n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      (Spec plain ((sublist (0::int) (4::int) plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist (4::int) ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (address::(int list)) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      (Spec plain address) \<longrightarrow>
      (k = (Zlength address)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < 72) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (address @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  EX address_2::(int list).
  \<lceil>(Spec plain address_2)\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength plain) + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength address_2) + 1) (address_2 @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength address_2) + 1) (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (s::int) (out::int) (address::(int list)) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      (Spec plain address) \<longrightarrow>
      (k = (Zlength address)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < 72) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (address @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  EX address_2::(int list).
  \<lceil>(Spec plain address_2)\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength plain) + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength address_2) + 1) (address_2 @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength address_2) + 1) (72::int)))))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (plain::(int list)) (s::int) (out::int) (address::(int list)) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      (Spec plain address) \<longrightarrow>
      (k = (Zlength address)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < 72) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (address @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  EX address_2::(int list).
  \<lceil>(Spec plain address_2)\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength plain) + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength address_2) + 1) (address_2 @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength address_2) + 1) (72::int))))))) \<or>
(
(\<forall> (plain::(int list)) (s::int) (out::int) (address::(int list)) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      (Spec plain address) \<longrightarrow>
      (k = (Zlength address)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < 72) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (address @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  EX address_2::(int list).
  \<lceil>(Spec plain address_2)\<rceil>\<^sub>p
  &&  (CharArray.full s ((Zlength plain) + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength address_2) + 1) (address_2 @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength address_2) + 1) (72::int)))))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int).
      ((1 <= (Zlength plain)) \<longrightarrow>
      ((Zlength plain) <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (valid_string plain) \<longrightarrow>
      ((string_length plain :: int) = (Zlength plain)) \<longrightarrow>
      ((string_length plain :: int) < INT_MAX) \<longrightarrow>
      ((  (store_string s plain)
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>(valid_string plain)\<rceil>\<^sub>p &&
  \<lceil>((string_length plain :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>((Zlength plain) <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(valid_string plain)\<rceil>\<^sub>p &&
  \<lceil>((string_length plain :: int) = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>((string_length plain :: int) < INT_MAX)\<rceil>\<^sub>p
  &&  (store_string s plain)
  ** (CharArray.undef_full out (72::int))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= marker)\<rceil>\<^sub>p &&
  \<lceil>((marker + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth marker plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(ru = (-1))\<rceil>\<^sub>p &&
  \<lceil>(k = 0)\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (plain @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= marker)\<rceil>\<^sub>p &&
  \<lceil>((marker + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth marker plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(ru = (-1))\<rceil>\<^sub>p &&
  \<lceil>(k = 0)\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (plain @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))))))"

abbreviation solver_partial_solve_wit_4 :: "bool" where
  "solver_partial_solve_wit_4 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= marker)\<rceil>\<^sub>p &&
  \<lceil>((marker + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth marker plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(ru = (-1))\<rceil>\<^sub>p &&
  \<lceil>(k = 0)\<rceil>\<^sub>p
  &&  (store_char (s + ((i + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s (i + 1) (0::int) (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))))))"

abbreviation solver_partial_solve_wit_5 :: "bool" where
  "solver_partial_solve_wit_5 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (marker::int) (n::int) (p::int) (i::int) (ru::int) (k::int).
      (((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114) \<longrightarrow>
      ((i + 1) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= i) \<longrightarrow>
      (i <= marker) \<longrightarrow>
      ((marker + 1) < n) \<longrightarrow>
      ((Znth marker plain 0) = 114) \<longrightarrow>
      ((Znth (marker + 1) plain 0) = 117) \<longrightarrow>
      (ru = (-1)) \<longrightarrow>
      (k = 0) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))) |-- (  \<lceil>((Znth i (plain @ ((0::int) # ([] :: int list))) 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= marker)\<rceil>\<^sub>p &&
  \<lceil>((marker + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth marker plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (marker + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(ru = (-1))\<rceil>\<^sub>p &&
  \<lceil>(k = 0)\<rceil>\<^sub>p
  &&  (store_char (s + ((i + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth (i + 1) (plain @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s (i + 1) (0::int) (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (72::int))))))"

abbreviation solver_partial_solve_wit_6 :: "bool" where
  "solver_partial_solve_wit_6 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) i plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i < p)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= p)\<rceil>\<^sub>p &&
  \<lceil>(k = i)\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (plain @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) i plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int))))))"

abbreviation solver_partial_solve_wit_7 :: "bool" where
  "solver_partial_solve_wit_7 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) i plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i < p)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= p)\<rceil>\<^sub>p &&
  \<lceil>(k = i)\<rceil>\<^sub>p
  &&  (undef_store_char (out + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) i plain :: (int list)))))))"

abbreviation solver_partial_solve_wit_8 :: "bool" where
  "solver_partial_solve_wit_8 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) i plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i < p)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= p)\<rceil>\<^sub>p &&
  \<lceil>(k = i)\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (plain @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) i plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int))))))"

abbreviation solver_partial_solve_wit_9 :: "bool" where
  "solver_partial_solve_wit_9 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) i plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i < p)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= p)\<rceil>\<^sub>p &&
  \<lceil>(k = i)\<rceil>\<^sub>p
  &&  (undef_store_char (out + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) i plain :: (int list)))))))"

abbreviation solver_partial_solve_wit_10 :: "bool" where
  "solver_partial_solve_wit_10 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) i plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i >= p)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= p)\<rceil>\<^sub>p &&
  \<lceil>(k = i)\<rceil>\<^sub>p
  &&  (undef_store_char (out + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) i plain :: (int list)))))))"

abbreviation solver_partial_solve_wit_11 :: "bool" where
  "solver_partial_solve_wit_11 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) i plain :: (int list)))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i >= p)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= p)\<rceil>\<^sub>p &&
  \<lceil>(k = i)\<rceil>\<^sub>p
  &&  (undef_store_char (out + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k (sublist (0::int) i plain :: (int list)))))))"

abbreviation solver_partial_solve_wit_12 :: "bool" where
  "solver_partial_solve_wit_12 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(i >= p)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= p)\<rceil>\<^sub>p &&
  \<lceil>(k = i)\<rceil>\<^sub>p
  &&  (undef_store_char (out + ((k + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_13 :: "bool" where
  "solver_partial_solve_wit_13 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(i >= p)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= p)\<rceil>\<^sub>p &&
  \<lceil>(k = i)\<rceil>\<^sub>p
  &&  (undef_store_char (out + ((k + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** (CharArray.seg out (0::int) (k + 1) ((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_14 :: "bool" where
  "solver_partial_solve_wit_14 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) (((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(i >= p)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= p)\<rceil>\<^sub>p &&
  \<lceil>(k = i)\<rceil>\<^sub>p
  &&  (undef_store_char (out + (((k + 1) + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** (CharArray.seg out (0::int) ((k + 1) + 1) (((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_15 :: "bool" where
  "solver_partial_solve_wit_15 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= p) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= p) \<longrightarrow>
      (k = i) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) (((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(i >= p)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= p)\<rceil>\<^sub>p &&
  \<lceil>(k = i)\<rceil>\<^sub>p
  &&  (undef_store_char (out + (((k + 1) + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** (CharArray.seg out (0::int) ((k + 1) + 1) (((sublist (0::int) i plain :: (int list)) @ ((58::int) # ([] :: int list))) @ ((47::int) # ([] :: int list))))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_16 :: "bool" where
  "solver_partial_solve_wit_16 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i < ru)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(p <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= ru)\<rceil>\<^sub>p &&
  \<lceil>(k = (i + 3))\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (plain @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))))
  ** (CharArray.undef_seg out k (72::int))))))"

abbreviation solver_partial_solve_wit_17 :: "bool" where
  "solver_partial_solve_wit_17 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i < ru)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(p <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= ru)\<rceil>\<^sub>p &&
  \<lceil>(k = (i + 3))\<rceil>\<^sub>p
  &&  (undef_store_char (out + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))))))))"

abbreviation solver_partial_solve_wit_18 :: "bool" where
  "solver_partial_solve_wit_18 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i < ru)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(p <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= ru)\<rceil>\<^sub>p &&
  \<lceil>(k = (i + 3))\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (plain @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))))
  ** (CharArray.undef_seg out k (72::int))))))"

abbreviation solver_partial_solve_wit_19 :: "bool" where
  "solver_partial_solve_wit_19 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i < ru)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(p <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= ru)\<rceil>\<^sub>p &&
  \<lceil>(k = (i + 3))\<rceil>\<^sub>p
  &&  (undef_store_char (out + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))))))))"

abbreviation solver_partial_solve_wit_20 :: "bool" where
  "solver_partial_solve_wit_20 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i >= ru)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(p <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= ru)\<rceil>\<^sub>p &&
  \<lceil>(k = (i + 3))\<rceil>\<^sub>p
  &&  (undef_store_char (out + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))))))))"

abbreviation solver_partial_solve_wit_21 :: "bool" where
  "solver_partial_solve_wit_21 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i >= ru)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(p <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= ru)\<rceil>\<^sub>p &&
  \<lceil>(k = (i + 3))\<rceil>\<^sub>p
  &&  (undef_store_char (out + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))))))))"

abbreviation solver_partial_solve_wit_22 :: "bool" where
  "solver_partial_solve_wit_22 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(i >= ru)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(p <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= ru)\<rceil>\<^sub>p &&
  \<lceil>(k = (i + 3))\<rceil>\<^sub>p
  &&  (undef_store_char (out + ((k + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_23 :: "bool" where
  "solver_partial_solve_wit_23 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(i >= ru)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(p <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= ru)\<rceil>\<^sub>p &&
  \<lceil>(k = (i + 3))\<rceil>\<^sub>p
  &&  (undef_store_char (out + ((k + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** (CharArray.seg out (0::int) (k + 1) (((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_24 :: "bool" where
  "solver_partial_solve_wit_24 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) ((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(i >= ru)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(p <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= ru)\<rceil>\<^sub>p &&
  \<lceil>(k = (i + 3))\<rceil>\<^sub>p
  &&  (undef_store_char (out + (((k + 1) + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** (CharArray.seg out (0::int) ((k + 1) + 1) ((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_25 :: "bool" where
  "solver_partial_solve_wit_25 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i >= ru) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (p <= i) \<longrightarrow>
      (i <= ru) \<longrightarrow>
      (k = (i + 3)) \<longrightarrow>
      ((  (CharArray.seg out (0::int) ((k + 1) + 1) ((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((k + 1) + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>(i >= ru)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(p <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= ru)\<rceil>\<^sub>p &&
  \<lceil>(k = (i + 3))\<rceil>\<^sub>p
  &&  (undef_store_char (out + (((k + 1) + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (((k + 1) + 1) + 1) (72::int))
  ** (CharArray.seg out (0::int) ((k + 1) + 1) ((((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ (sublist p i plain :: (int list)))) @ ((46::int) # ([] :: int list))) @ ((114::int) # ([] :: int list))))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_partial_solve_wit_26 :: "bool" where
  "solver_partial_solve_wit_26 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>((ru + 2) < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(k = (ru + 6))\<rceil>\<^sub>p
  &&  (undef_store_char (out + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))))))"

abbreviation solver_partial_solve_wit_27 :: "bool" where
  "solver_partial_solve_wit_27 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (k::int).
      (((ru + 2) < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      (k = (ru + 6)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>((ru + 2) < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>(k = (ru + 6))\<rceil>\<^sub>p
  &&  (undef_store_char (out + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ ((46::int) # ((114::int) # ((117::int) # ([] :: int list))))))))))))"

abbreviation solver_partial_solve_wit_28 :: "bool" where
  "solver_partial_solve_wit_28 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(k = (i + 5))\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (plain @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))))
  ** (CharArray.undef_seg out k (72::int))))))"

abbreviation solver_partial_solve_wit_29 :: "bool" where
  "solver_partial_solve_wit_29 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((102::int) # ((116::int) # ((112::int) # ([] :: int list)))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(k = (i + 5))\<rceil>\<^sub>p
  &&  (undef_store_char (out + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))))))))"

abbreviation solver_partial_solve_wit_30 :: "bool" where
  "solver_partial_solve_wit_30 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(k = (i + 5))\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (plain @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i s i (0::int) (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))))
  ** (CharArray.undef_seg out k (72::int))))))"

abbreviation solver_partial_solve_wit_31 :: "bool" where
  "solver_partial_solve_wit_31 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (n::int) (p::int) (ru::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list)))))) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 2) < n) \<longrightarrow>
      ((Znth ru plain 0) = 114) \<longrightarrow>
      ((Znth (ru + 1) plain 0) = 117) \<longrightarrow>
      ((ru + 2) <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (k = (i + 5)) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))))
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) p plain :: (int list)) = ((104::int) # ((116::int) # ((116::int) # ((112::int) # ([] :: int list))))))\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) < n)\<rceil>\<^sub>p &&
  \<lceil>((Znth ru plain 0) = 114)\<rceil>\<^sub>p &&
  \<lceil>((Znth (ru + 1) plain 0) = 117)\<rceil>\<^sub>p &&
  \<lceil>((ru + 2) <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(k = (i + 5))\<rceil>\<^sub>p
  &&  (undef_store_char (out + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k ((sublist (0::int) p plain :: (int list)) @ (((58::int) # ((47::int) # ((47::int) # ([] :: int list)))) @ ((sublist p ru plain :: (int list)) @ (((46::int) # ((114::int) # ((117::int) # ([] :: int list)))) @ (((47::int) # ([] :: int list)) @ (sublist (ru + 2) i plain :: (int list))))))))))))"

abbreviation solver_partial_solve_wit_32 :: "bool" where
  "solver_partial_solve_wit_32 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (address::(int list)) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 3) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      (Spec plain address) \<longrightarrow>
      (k = (Zlength address)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < 72) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k address)
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 3)\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(Spec plain address)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength address))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < 72)\<rceil>\<^sub>p
  &&  (undef_store_char (out + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k address)))))"

abbreviation solver_partial_solve_wit_33 :: "bool" where
  "solver_partial_solve_wit_33 \<equiv>
    (\<forall> (plain::(int list)) (s::int) (out::int) (address::(int list)) (n::int) (p::int) (ru::int) (k::int).
      ((n = (Zlength plain)) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 50) \<longrightarrow>
      (Pre plain) \<longrightarrow>
      (p = 4) \<longrightarrow>
      ((p + 1) <= ru) \<longrightarrow>
      ((ru + 1) < n) \<longrightarrow>
      (Spec plain address) \<longrightarrow>
      (k = (Zlength address)) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k < 72) \<longrightarrow>
      ((  (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k address)
  ** (CharArray.undef_seg out k (72::int))) |-- (  \<lceil>(n = (Zlength plain))\<rceil>\<^sub>p &&
  \<lceil>(1 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= 50)\<rceil>\<^sub>p &&
  \<lceil>(Pre plain)\<rceil>\<^sub>p &&
  \<lceil>(p = 4)\<rceil>\<^sub>p &&
  \<lceil>((p + 1) <= ru)\<rceil>\<^sub>p &&
  \<lceil>((ru + 1) < n)\<rceil>\<^sub>p &&
  \<lceil>(Spec plain address)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength address))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k < 72)\<rceil>\<^sub>p
  &&  (undef_store_char (out + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg out (k + 1) (72::int))
  ** (CharArray.full s (n + 1) (plain @ ((0::int) # ([] :: int list))))
  ** (CharArray.seg out (0::int) k address)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "Spec", "CharArray.undef_seg", "CharArray.seg", "sublist", "CharArray.undef_full", "INT_MAX", "Stdlib_StringLib.valid_string", "Pre", "Zlength", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P022_245B_internet_address_goal_Operations  + qcp_strategy_1: string_strategy_goal.string_Strategy_Correct 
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
  and proof_of_solver_safety_wit_19: "solver_safety_wit_19"
  and proof_of_solver_safety_wit_20: "solver_safety_wit_20"
  and proof_of_solver_safety_wit_21: "solver_safety_wit_21"
  and proof_of_solver_safety_wit_22: "solver_safety_wit_22"
  and proof_of_solver_safety_wit_23: "solver_safety_wit_23"
  and proof_of_solver_safety_wit_24: "solver_safety_wit_24"
  and proof_of_solver_safety_wit_25: "solver_safety_wit_25"
  and proof_of_solver_safety_wit_26: "solver_safety_wit_26"
  and proof_of_solver_safety_wit_27: "solver_safety_wit_27"
  and proof_of_solver_safety_wit_28: "solver_safety_wit_28"
  and proof_of_solver_safety_wit_29: "solver_safety_wit_29"
  and proof_of_solver_safety_wit_30: "solver_safety_wit_30"
  and proof_of_solver_safety_wit_31: "solver_safety_wit_31"
  and proof_of_solver_safety_wit_32: "solver_safety_wit_32"
  and proof_of_solver_safety_wit_33: "solver_safety_wit_33"
  and proof_of_solver_safety_wit_34: "solver_safety_wit_34"
  and proof_of_solver_safety_wit_35: "solver_safety_wit_35"
  and proof_of_solver_safety_wit_36: "solver_safety_wit_36"
  and proof_of_solver_safety_wit_37: "solver_safety_wit_37"
  and proof_of_solver_safety_wit_38: "solver_safety_wit_38"
  and proof_of_solver_safety_wit_39: "solver_safety_wit_39"
  and proof_of_solver_safety_wit_40: "solver_safety_wit_40"
  and proof_of_solver_safety_wit_41: "solver_safety_wit_41"
  and proof_of_solver_safety_wit_42: "solver_safety_wit_42"
  and proof_of_solver_safety_wit_43: "solver_safety_wit_43"
  and proof_of_solver_safety_wit_44: "solver_safety_wit_44"
  and proof_of_solver_safety_wit_45: "solver_safety_wit_45"
  and proof_of_solver_safety_wit_46: "solver_safety_wit_46"
  and proof_of_solver_safety_wit_47: "solver_safety_wit_47"
  and proof_of_solver_safety_wit_48: "solver_safety_wit_48"
  and proof_of_solver_safety_wit_49: "solver_safety_wit_49"
  and proof_of_solver_safety_wit_50: "solver_safety_wit_50"
  and proof_of_solver_safety_wit_51: "solver_safety_wit_51"
  and proof_of_solver_safety_wit_52: "solver_safety_wit_52"
  and proof_of_solver_safety_wit_53: "solver_safety_wit_53"
  and proof_of_solver_safety_wit_54: "solver_safety_wit_54"
  and proof_of_solver_safety_wit_55: "solver_safety_wit_55"
  and proof_of_solver_safety_wit_56: "solver_safety_wit_56"
  and proof_of_solver_safety_wit_57: "solver_safety_wit_57"
  and proof_of_solver_safety_wit_58: "solver_safety_wit_58"
  and proof_of_solver_safety_wit_59: "solver_safety_wit_59"
  and proof_of_solver_safety_wit_60: "solver_safety_wit_60"
  and proof_of_solver_safety_wit_61: "solver_safety_wit_61"
  and proof_of_solver_safety_wit_62: "solver_safety_wit_62"
  and proof_of_solver_safety_wit_63: "solver_safety_wit_63"
  and proof_of_solver_safety_wit_64: "solver_safety_wit_64"
  and proof_of_solver_safety_wit_65: "solver_safety_wit_65"
  and proof_of_solver_safety_wit_66: "solver_safety_wit_66"
  and proof_of_solver_safety_wit_67: "solver_safety_wit_67"
  and proof_of_solver_safety_wit_68: "solver_safety_wit_68"
  and proof_of_solver_safety_wit_69: "solver_safety_wit_69"
  and proof_of_solver_safety_wit_70: "solver_safety_wit_70"
  and proof_of_solver_safety_wit_71: "solver_safety_wit_71"
  and proof_of_solver_safety_wit_72: "solver_safety_wit_72"
  and proof_of_solver_safety_wit_73: "solver_safety_wit_73"
  and proof_of_solver_safety_wit_74: "solver_safety_wit_74"
  and proof_of_solver_safety_wit_75: "solver_safety_wit_75"
  and proof_of_solver_safety_wit_76: "solver_safety_wit_76"
  and proof_of_solver_safety_wit_77: "solver_safety_wit_77"
  and proof_of_solver_safety_wit_78: "solver_safety_wit_78"
  and proof_of_solver_safety_wit_79: "solver_safety_wit_79"
  and proof_of_solver_safety_wit_80: "solver_safety_wit_80"
  and proof_of_solver_safety_wit_81: "solver_safety_wit_81"
  and proof_of_solver_safety_wit_82: "solver_safety_wit_82"
  and proof_of_solver_safety_wit_83: "solver_safety_wit_83"
  and proof_of_solver_safety_wit_84: "solver_safety_wit_84"
  and proof_of_solver_safety_wit_85: "solver_safety_wit_85"
  and proof_of_solver_safety_wit_86: "solver_safety_wit_86"
  and proof_of_solver_safety_wit_87: "solver_safety_wit_87"
  and proof_of_solver_safety_wit_88: "solver_safety_wit_88"
  and proof_of_solver_safety_wit_89: "solver_safety_wit_89"
  and proof_of_solver_safety_wit_90: "solver_safety_wit_90"
  and proof_of_solver_safety_wit_91: "solver_safety_wit_91"
  and proof_of_solver_safety_wit_92: "solver_safety_wit_92"
  and proof_of_solver_safety_wit_93: "solver_safety_wit_93"
  and proof_of_solver_safety_wit_94: "solver_safety_wit_94"
  and proof_of_solver_safety_wit_95: "solver_safety_wit_95"
  and proof_of_solver_safety_wit_96: "solver_safety_wit_96"
  and proof_of_solver_safety_wit_97: "solver_safety_wit_97"
  and proof_of_solver_safety_wit_98: "solver_safety_wit_98"
  and proof_of_solver_safety_wit_99: "solver_safety_wit_99"
  and proof_of_solver_safety_wit_100: "solver_safety_wit_100"
  and proof_of_solver_safety_wit_101: "solver_safety_wit_101"
  and proof_of_solver_safety_wit_102: "solver_safety_wit_102"
  and proof_of_solver_safety_wit_103: "solver_safety_wit_103"
  and proof_of_solver_safety_wit_104: "solver_safety_wit_104"
  and proof_of_solver_safety_wit_105: "solver_safety_wit_105"
  and proof_of_solver_safety_wit_106: "solver_safety_wit_106"
  and proof_of_solver_safety_wit_107: "solver_safety_wit_107"
  and proof_of_solver_safety_wit_108: "solver_safety_wit_108"
  and proof_of_solver_safety_wit_109: "solver_safety_wit_109"
  and proof_of_solver_safety_wit_110: "solver_safety_wit_110"
  and proof_of_solver_safety_wit_111: "solver_safety_wit_111"
  and proof_of_solver_safety_wit_112: "solver_safety_wit_112"
  and proof_of_solver_safety_wit_113: "solver_safety_wit_113"
  and proof_of_solver_safety_wit_114: "solver_safety_wit_114"
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2_1: "solver_entail_wit_2_1"
  and proof_of_solver_entail_wit_2_2: "solver_entail_wit_2_2"
  and proof_of_solver_entail_wit_3_1: "solver_entail_wit_3_1"
  and proof_of_solver_entail_wit_3_2: "solver_entail_wit_3_2"
  and proof_of_solver_entail_wit_4_1: "solver_entail_wit_4_1"
  and proof_of_solver_entail_wit_4_2: "solver_entail_wit_4_2"
  and proof_of_solver_entail_wit_4_3: "solver_entail_wit_4_3"
  and proof_of_solver_entail_wit_4_4: "solver_entail_wit_4_4"
  and proof_of_solver_entail_wit_5_1: "solver_entail_wit_5_1"
  and proof_of_solver_entail_wit_5_2: "solver_entail_wit_5_2"
  and proof_of_solver_entail_wit_6_1: "solver_entail_wit_6_1"
  and proof_of_solver_entail_wit_6_2: "solver_entail_wit_6_2"
  and proof_of_solver_entail_wit_7_1: "solver_entail_wit_7_1"
  and proof_of_solver_entail_wit_7_2: "solver_entail_wit_7_2"
  and proof_of_solver_entail_wit_8_1: "solver_entail_wit_8_1"
  and proof_of_solver_entail_wit_8_2: "solver_entail_wit_8_2"
  and proof_of_solver_entail_wit_9_1: "solver_entail_wit_9_1"
  and proof_of_solver_entail_wit_9_2: "solver_entail_wit_9_2"
  and proof_of_solver_entail_wit_10_1: "solver_entail_wit_10_1"
  and proof_of_solver_entail_wit_10_2: "solver_entail_wit_10_2"
  and proof_of_solver_entail_wit_11_1: "solver_entail_wit_11_1"
  and proof_of_solver_entail_wit_11_2: "solver_entail_wit_11_2"
  and proof_of_solver_entail_wit_12_1: "solver_entail_wit_12_1"
  and proof_of_solver_entail_wit_12_2: "solver_entail_wit_12_2"
  and proof_of_solver_entail_wit_13_1: "solver_entail_wit_13_1"
  and proof_of_solver_entail_wit_13_2: "solver_entail_wit_13_2"
  and proof_of_solver_entail_wit_13_3: "solver_entail_wit_13_3"
  and proof_of_solver_entail_wit_13_4: "solver_entail_wit_13_4"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_partial_solve_wit_1: "solver_partial_solve_wit_1"
  and proof_of_solver_partial_solve_wit_2: "solver_partial_solve_wit_2"
  and proof_of_solver_partial_solve_wit_3: "solver_partial_solve_wit_3"
  and proof_of_solver_partial_solve_wit_4: "solver_partial_solve_wit_4"
  and proof_of_solver_partial_solve_wit_5: "solver_partial_solve_wit_5"
  and proof_of_solver_partial_solve_wit_6: "solver_partial_solve_wit_6"
  and proof_of_solver_partial_solve_wit_7: "solver_partial_solve_wit_7"
  and proof_of_solver_partial_solve_wit_8: "solver_partial_solve_wit_8"
  and proof_of_solver_partial_solve_wit_9: "solver_partial_solve_wit_9"
  and proof_of_solver_partial_solve_wit_10: "solver_partial_solve_wit_10"
  and proof_of_solver_partial_solve_wit_11: "solver_partial_solve_wit_11"
  and proof_of_solver_partial_solve_wit_12: "solver_partial_solve_wit_12"
  and proof_of_solver_partial_solve_wit_13: "solver_partial_solve_wit_13"
  and proof_of_solver_partial_solve_wit_14: "solver_partial_solve_wit_14"
  and proof_of_solver_partial_solve_wit_15: "solver_partial_solve_wit_15"
  and proof_of_solver_partial_solve_wit_16: "solver_partial_solve_wit_16"
  and proof_of_solver_partial_solve_wit_17: "solver_partial_solve_wit_17"
  and proof_of_solver_partial_solve_wit_18: "solver_partial_solve_wit_18"
  and proof_of_solver_partial_solve_wit_19: "solver_partial_solve_wit_19"
  and proof_of_solver_partial_solve_wit_20: "solver_partial_solve_wit_20"
  and proof_of_solver_partial_solve_wit_21: "solver_partial_solve_wit_21"
  and proof_of_solver_partial_solve_wit_22: "solver_partial_solve_wit_22"
  and proof_of_solver_partial_solve_wit_23: "solver_partial_solve_wit_23"
  and proof_of_solver_partial_solve_wit_24: "solver_partial_solve_wit_24"
  and proof_of_solver_partial_solve_wit_25: "solver_partial_solve_wit_25"
  and proof_of_solver_partial_solve_wit_26: "solver_partial_solve_wit_26"
  and proof_of_solver_partial_solve_wit_27: "solver_partial_solve_wit_27"
  and proof_of_solver_partial_solve_wit_28: "solver_partial_solve_wit_28"
  and proof_of_solver_partial_solve_wit_29: "solver_partial_solve_wit_29"
  and proof_of_solver_partial_solve_wit_30: "solver_partial_solve_wit_30"
  and proof_of_solver_partial_solve_wit_31: "solver_partial_solve_wit_31"
  and proof_of_solver_partial_solve_wit_32: "solver_partial_solve_wit_32"
  and proof_of_solver_partial_solve_wit_33: "solver_partial_solve_wit_33"

end
