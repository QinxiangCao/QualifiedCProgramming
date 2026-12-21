theory P018_1146B_hate_a_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_string.Stdlib_StringLib" "P018_1146B_hate_a_lib" "Strategy_string.string_strategy_goal" "P018_1146B_hate_a_c_program"
begin

named_theorems P018_1146B_hate_a_goal_vc_proofs "Primary VC proofs"

locale P018_1146B_hate_a_goal_Operations = QCP32BE_Operations  + CEnv P018_1146B_hate_a_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> P018_1146B_hate_a_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (retval::int).
      ((retval = (string_length given_data :: int)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (valid_string given_data) \<longrightarrow>
      ((string_length given_data :: int) = (Zlength given_data)) \<longrightarrow>
      ((string_length given_data :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''k'') # INT |->_)
  ** (store_string out given_data)
  ** (CharArray.full given ((string_length given_data :: int) + 1) (c_string given_data :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_seg out ((string_length given_data :: int) + 1) (100005::int))
  ** (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (retval::int).
      ((retval = (string_length given_data :: int)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (valid_string given_data) \<longrightarrow>
      ((string_length given_data :: int) = (Zlength given_data)) \<longrightarrow>
      ((string_length given_data :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> 0)
  ** (store_string out given_data)
  ** (CharArray.full given ((string_length given_data :: int) + 1) (c_string given_data :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** (CharArray.undef_seg out ((string_length given_data :: int) + 1) (100005::int))
  ** (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(97 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 97)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') (k + 1) (filtered @ ((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') (k + 1) (100005::int))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))) |-- (  \<lceil>((k + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (k + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') (k + 1) (filtered @ ((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') (k + 1) (100005::int))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') (k + 1) (filtered @ ((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') (k + 1) (100005::int))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_7 :: "bool" where
  "solver_safety_wit_7 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') (k + 1) (filtered @ ((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') (k + 1) (100005::int))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> (k + 1))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_8 :: "bool" where
  "solver_safety_wit_8 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) = 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_9 :: "bool" where
  "solver_safety_wit_9 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) = 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_10 :: "bool" where
  "solver_safety_wit_10 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_11 :: "bool" where
  "solver_safety_wit_11 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int) (filtered_2::(int list)).
      ((k = (Zlength filtered_2)) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) ~= 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12 :: "bool" where
  "solver_safety_wit_12 \<equiv>
    (
(\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''prefix'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''suffix'') # INT |-> (k \<div> 2))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>((n - (k \<div> 2)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (n - (k \<div> 2)))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j_id753::int. (((0 <= j_id753) & (j_id753 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id753 given_data 0)) & ((Znth j_id753 given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''prefix'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''suffix'') # INT |-> (k \<div> 2))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>((n - (k \<div> 2)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (n - (k \<div> 2)))\<rceil>\<^sub>p)))))"

abbreviation solver_safety_wit_12_split_goal_1 :: "bool" where
  "solver_safety_wit_12_split_goal_1 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''prefix'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''suffix'') # INT |-> (k \<div> 2))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>((n - (k \<div> 2)) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_12_split_goal_2 :: "bool" where
  "solver_safety_wit_12_split_goal_2 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''prefix'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''suffix'') # INT |-> (k \<div> 2))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>((INT_MIN) <= (n - (k \<div> 2)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_13 :: "bool" where
  "solver_safety_wit_13 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''suffix'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>((k ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_14 :: "bool" where
  "solver_safety_wit_14 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) = 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''suffix'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_15 :: "bool" where
  "solver_safety_wit_15 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''suffix'') # INT |-> suffix)
  ** ((cenv_variable_address qcp_selected_env ''prefix'') # INT |-> prefix)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(97 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 97)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_16 :: "bool" where
  "solver_safety_wit_16 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int) (filtered_2::(int list)).
      ((k = (Zlength filtered_2)) \<longrightarrow>
      ((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) = 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''suffix'') # INT |-> suffix)
  ** ((cenv_variable_address qcp_selected_env ''prefix'') # INT |-> prefix)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_17 :: "bool" where
  "solver_safety_wit_17 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''suffix'') # INT |-> suffix)
  ** ((cenv_variable_address qcp_selected_env ''prefix'') # INT |-> prefix)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_18 :: "bool" where
  "solver_safety_wit_18 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''suffix'') # INT |-> suffix)
  ** ((cenv_variable_address qcp_selected_env ''prefix'') # INT |-> prefix)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_19 :: "bool" where
  "solver_safety_wit_19 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''suffix'') # INT |-> suffix)
  ** ((cenv_variable_address qcp_selected_env ''prefix'') # INT |-> prefix)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_20 :: "bool" where
  "solver_safety_wit_20 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      ((i < suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''suffix'') # INT |-> suffix)
  ** ((cenv_variable_address qcp_selected_env ''prefix'') # INT |-> prefix)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>((prefix + i) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (prefix + i))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_21 :: "bool" where
  "solver_safety_wit_21 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int) (filtered_2::(int list)).
      ((k = (Zlength filtered_2)) \<longrightarrow>
      ((Znth i filtered 0) ~= (Znth (prefix + i) (given_data @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      (i < suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''suffix'') # INT |-> suffix)
  ** ((cenv_variable_address qcp_selected_env ''prefix'') # INT |-> prefix)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_22 :: "bool" where
  "solver_safety_wit_22 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      ((i >= suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''suffix'') # INT |-> suffix)
  ** ((cenv_variable_address qcp_selected_env ''prefix'') # INT |-> prefix)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_23 :: "bool" where
  "solver_safety_wit_23 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      (((Znth i filtered 0) = (Znth (prefix + i) (given_data @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      (i < suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''suffix'') # INT |-> suffix)
  ** ((cenv_variable_address qcp_selected_env ''prefix'') # INT |-> prefix)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_24 :: "bool" where
  "solver_safety_wit_24 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      (((Znth i filtered 0) = (Znth (prefix + i) (given_data @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      (i < suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** ((cenv_variable_address qcp_selected_env ''suffix'') # INT |-> suffix)
  ** ((cenv_variable_address qcp_selected_env ''prefix'') # INT |-> prefix)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_25 :: "bool" where
  "solver_safety_wit_25 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int) (filtered_2::(int list)).
      ((k = (Zlength filtered_2)) \<longrightarrow>
      (i >= suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''k'') # INT |-> k)
  ** (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))
  ** (CharArray.full out ((Zlength given_data) + 1) (replace_Znth prefix (0::int) (given_data @ ((0::int) # ([] :: int list))) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''given'') # PTR |-> given)
  ** ((cenv_variable_address qcp_selected_env ''out'') # PTR |-> out)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** ((cenv_variable_address qcp_selected_env ''suffix'') # INT |-> suffix)
  ** ((cenv_variable_address qcp_selected_env ''prefix'') # INT |-> prefix)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1 :: "bool" where
  "solver_entail_wit_1 \<equiv>
    (
(\<forall> (given_data::(int list)) (given::int) (out::int).
      ((1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth i given_data 0)) & ((Znth i given_data 0) <= 122)))) \<longrightarrow>
      ((  (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (100005::int))) |-- (  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(valid_string given_data)\<rceil>\<^sub>p &&
  \<lceil>((string_length given_data :: int) = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((string_length given_data :: int) < INT_MAX)\<rceil>\<^sub>p
  &&  (store_string given given_data)
  ** (CharArray.undef_full out ((string_length given_data :: int) + 1))
  ** (CharArray.undef_seg out ((string_length given_data :: int) + 1) (100005::int))
  ** (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))))))) \<or>
(
(\<forall> (given_data::(int list)) (given::int) (out::int).
      ((1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> i_id771::int. (((0 <= i_id771) & (i_id771 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth i_id771 given_data 0)) & ((Znth i_id771 given_data 0) <= 122)))) \<longrightarrow>
      ((  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (100005::int))) |-- (  \<lceil>((string_length given_data :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((string_length given_data :: int) = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(valid_string given_data)\<rceil>\<^sub>p
  &&  (CharArray.full given ((string_length given_data :: int) + 1) (c_string given_data :: (int list)))
  ** (CharArray.undef_full out ((string_length given_data :: int) + 1))
  ** (CharArray.undef_seg out ((string_length given_data :: int) + 1) (100005::int)))))))"

abbreviation solver_entail_wit_1_split_goal_1 :: "bool" where
  "solver_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int).
      ((1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth i given_data 0)) & ((Znth i given_data 0) <= 122)))) \<longrightarrow>
      ((  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (100005::int))) |-- (  \<lceil>((string_length given_data :: int) < INT_MAX)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1_split_goal_2 :: "bool" where
  "solver_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int).
      ((1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth i given_data 0)) & ((Znth i given_data 0) <= 122)))) \<longrightarrow>
      ((  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (100005::int))) |-- (  \<lceil>((string_length given_data :: int) = (Zlength given_data))\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1_split_goal_3 :: "bool" where
  "solver_entail_wit_1_split_goal_3 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int).
      ((1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth i given_data 0)) & ((Znth i given_data 0) <= 122)))) \<longrightarrow>
      ((  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (100005::int))) |-- (  \<lceil>(valid_string given_data)\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_1_split_goal_spatial :: "bool" where
  "solver_entail_wit_1_split_goal_spatial \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int).
      ((1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> i::int. (((0 <= i) & (i < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth i given_data 0)) & ((Znth i given_data 0) <= 122)))) \<longrightarrow>
      ((  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_full out (100005::int))) |-- (  (CharArray.full given ((string_length given_data :: int) + 1) (c_string given_data :: (int list)))
  ** (CharArray.undef_full out ((string_length given_data :: int) + 1))
  ** (CharArray.undef_seg out ((string_length given_data :: int) + 1) (100005::int))))))"

abbreviation solver_entail_wit_2 :: "bool" where
  "solver_entail_wit_2 \<equiv>
    (
(\<forall> (given_data::(int list)) (given::int) (out::int) (retval::int).
      ((retval = (string_length given_data :: int)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (valid_string given_data) \<longrightarrow>
      ((string_length given_data :: int) = (Zlength given_data)) \<longrightarrow>
      ((string_length given_data :: int) < INT_MAX) \<longrightarrow>
      ((  (store_string out given_data)
  ** (CharArray.full given ((string_length given_data :: int) + 1) (c_string given_data :: (int list)))
  ** (CharArray.undef_seg out ((string_length given_data :: int) + 1) (100005::int))
  ** (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))) |-- (  EX filtered::(int list).
  \<lceil>(retval = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id777::int. (((0 <= j_id777) & (j_id777 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id777 given_data 0)) & ((Znth j_id777 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= retval)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 = (Zlength filtered))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data (0::int) filtered)\<rceil>\<^sub>p
  &&  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') (0::int) filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') (0::int) (100005::int))))))) \<or>
(
(\<forall> (given_data::(int list)) (given::int) (out::int) (retval::int).
      ((retval = (string_length given_data :: int)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j_id778::int. (((0 <= j_id778) & (j_id778 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id778 given_data 0)) & ((Znth j_id778 given_data 0) <= 122)))) \<longrightarrow>
      (valid_string given_data) \<longrightarrow>
      ((string_length given_data :: int) = (Zlength given_data)) \<longrightarrow>
      ((string_length given_data :: int) < INT_MAX) \<longrightarrow>
      ((  (CharArray.full out ((string_length given_data :: int) + 1) (c_string given_data :: (int list)))
  ** (CharArray.full given ((string_length given_data :: int) + 1) (c_string given_data :: (int list)))) |-- (  \<lceil>(FilteredPrefix given_data (0::int) ([] :: int list))\<rceil>\<^sub>p &&
  \<lceil>(0 = (Zlength ([] :: int list)))\<rceil>\<^sub>p
  &&  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list)))))))))"

abbreviation solver_entail_wit_2_split_goal_1 :: "bool" where
  "solver_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (retval::int).
      ((retval = (string_length given_data :: int)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (valid_string given_data) \<longrightarrow>
      ((string_length given_data :: int) = (Zlength given_data)) \<longrightarrow>
      ((string_length given_data :: int) < INT_MAX) \<longrightarrow>
      ((  (CharArray.full out ((string_length given_data :: int) + 1) (c_string given_data :: (int list)))
  ** (CharArray.full given ((string_length given_data :: int) + 1) (c_string given_data :: (int list)))) |-- (  \<lceil>(FilteredPrefix given_data (0::int) ([] :: int list))\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_2_split_goal_2 :: "bool" where
  "solver_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (retval::int).
      ((retval = (string_length given_data :: int)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (valid_string given_data) \<longrightarrow>
      ((string_length given_data :: int) = (Zlength given_data)) \<longrightarrow>
      ((string_length given_data :: int) < INT_MAX) \<longrightarrow>
      ((  (CharArray.full out ((string_length given_data :: int) + 1) (c_string given_data :: (int list)))
  ** (CharArray.full given ((string_length given_data :: int) + 1) (c_string given_data :: (int list)))) |-- (  \<lceil>(0 = (Zlength ([] :: int list)))\<rceil>\<^sub>p))))"

abbreviation solver_entail_wit_2_split_goal_spatial :: "bool" where
  "solver_entail_wit_2_split_goal_spatial \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (retval::int).
      ((retval = (string_length given_data :: int)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (valid_string given_data) \<longrightarrow>
      ((string_length given_data :: int) = (Zlength given_data)) \<longrightarrow>
      ((string_length given_data :: int) < INT_MAX) \<longrightarrow>
      ((  (CharArray.full out ((string_length given_data :: int) + 1) (c_string given_data :: (int list)))
  ** (CharArray.full given ((string_length given_data :: int) + 1) (c_string given_data :: (int list)))) |-- (  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))))))"

abbreviation solver_entail_wit_3_1 :: "bool" where
  "solver_entail_wit_3_1 \<equiv>
    (
(\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') (k + 1) (filtered @ ((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') (k + 1) (100005::int))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))) |-- (  EX filtered_2::(int list).
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id783::int. (((0 <= j_id783) & (j_id783 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id783 given_data 0)) & ((Znth j_id783 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (k + 1))\<rceil>\<^sub>p &&
  \<lceil>((k + 1) <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((k + 1) = (Zlength filtered_2))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data (i + 1) filtered_2)\<rceil>\<^sub>p
  &&  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') (k + 1) filtered_2)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') (k + 1) (100005::int))))))) \<or>
(
(\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (i::int) (k::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j_id784::int. (((0 <= j_id784) & (j_id784 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id784 given_data 0)) & ((Znth j_id784 given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(FilteredPrefix given_data (i + 1) (filtered @ ((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))\<rceil>\<^sub>p &&
  \<lceil>((k + 1) = (Zlength (filtered @ ((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) # ([] :: int list)))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_3_1_split_goal_1 :: "bool" where
  "solver_entail_wit_3_1_split_goal_1 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (i::int) (k::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      (FilteredPrefix given_data (i + 1) (filtered @ ((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) # ([] :: int list))))))"

abbreviation solver_entail_wit_3_1_split_goal_2 :: "bool" where
  "solver_entail_wit_3_1_split_goal_2 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (i::int) (k::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k + 1) = (Zlength (filtered @ ((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) # ([] :: int list)))))))"

abbreviation solver_entail_wit_3_2 :: "bool" where
  "solver_entail_wit_3_2 \<equiv>
    (
(\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) = 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  EX filtered_2::(int list).
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id788::int. (((0 <= j_id788) & (j_id788 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id788 given_data 0)) & ((Znth j_id788 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered_2))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data (i + 1) filtered_2)\<rceil>\<^sub>p
  &&  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered_2)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))))))) \<or>
(
(\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (i::int) (k::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) = 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j_id789::int. (((0 <= j_id789) & (j_id789 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id789 given_data 0)) & ((Znth j_id789 given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(FilteredPrefix given_data (i + 1) filtered)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_3_2_split_goal_1 :: "bool" where
  "solver_entail_wit_3_2_split_goal_1 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (i::int) (k::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) = 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      (FilteredPrefix given_data (i + 1) filtered)))"

abbreviation solver_entail_wit_4 :: "bool" where
  "solver_entail_wit_4 \<equiv>
    (
(\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) = 0) \<longrightarrow>
      ((  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  EX filtered_2::(int list).
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id792::int. (((0 <= j_id792) & (j_id792 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id792 given_data 0)) & ((Znth j_id792 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered_2))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data n filtered_2)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (k \<div> 2))\<rceil>\<^sub>p &&
  \<lceil>(k = (2 * (k \<div> 2)))\<rceil>\<^sub>p &&
  \<lceil>((n - (k \<div> 2)) = (n - (k \<div> 2)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (n - (k \<div> 2)))\<rceil>\<^sub>p &&
  \<lceil>((n - (k \<div> 2)) <= n)\<rceil>\<^sub>p &&
  \<lceil>((n - (k \<div> 2)) <= (n - (k \<div> 2)))\<rceil>\<^sub>p &&
  \<lceil>((n - (k \<div> 2)) <= n)\<rceil>\<^sub>p &&
  \<lceil>(NoAInterval given_data (n - (k \<div> 2)) (n - (k \<div> 2)))\<rceil>\<^sub>p
  &&  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered_2)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))))))) \<or>
(
(\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j_id793::int. (((0 <= j_id793) & (j_id793 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id793 given_data 0)) & ((Znth j_id793 given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) = 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(NoAInterval given_data (n - (k \<div> 2)) (n - (k \<div> 2)))\<rceil>\<^sub>p &&
  \<lceil>((n - (k \<div> 2)) <= n)\<rceil>\<^sub>p &&
  \<lceil>((n - (k \<div> 2)) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (n - (k \<div> 2)))\<rceil>\<^sub>p &&
  \<lceil>(k = (2 * (k \<div> 2)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (k \<div> 2))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data n filtered)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_4_split_goal_1 :: "bool" where
  "solver_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) = 0) \<longrightarrow>
      (NoAInterval given_data (n - (k \<div> 2)) (n - (k \<div> 2)))))"

abbreviation solver_entail_wit_4_split_goal_2 :: "bool" where
  "solver_entail_wit_4_split_goal_2 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) = 0) \<longrightarrow>
      ((n - (k \<div> 2)) <= n)))"

abbreviation solver_entail_wit_4_split_goal_3 :: "bool" where
  "solver_entail_wit_4_split_goal_3 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) = 0) \<longrightarrow>
      ((n - (k \<div> 2)) <= n)))"

abbreviation solver_entail_wit_4_split_goal_4 :: "bool" where
  "solver_entail_wit_4_split_goal_4 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) = 0) \<longrightarrow>
      (0 <= (n - (k \<div> 2)))))"

abbreviation solver_entail_wit_4_split_goal_5 :: "bool" where
  "solver_entail_wit_4_split_goal_5 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) = 0) \<longrightarrow>
      (k = (2 * (k \<div> 2)))))"

abbreviation solver_entail_wit_4_split_goal_6 :: "bool" where
  "solver_entail_wit_4_split_goal_6 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) = 0) \<longrightarrow>
      (0 <= (k \<div> 2))))"

abbreviation solver_entail_wit_4_split_goal_7 :: "bool" where
  "solver_entail_wit_4_split_goal_7 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) = 0) \<longrightarrow>
      (FilteredPrefix given_data n filtered)))"

abbreviation solver_entail_wit_5 :: "bool" where
  "solver_entail_wit_5 \<equiv>
    (
(\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  EX filtered_2::(int list).
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id802::int. (((0 <= j_id802) & (j_id802 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id802 given_data 0)) & ((Znth j_id802 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered_2))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data n filtered_2)\<rceil>\<^sub>p &&
  \<lceil>(0 <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(k = (2 * suffix))\<rceil>\<^sub>p &&
  \<lceil>(prefix = (n - suffix))\<rceil>\<^sub>p &&
  \<lceil>(0 <= prefix)\<rceil>\<^sub>p &&
  \<lceil>(prefix <= n)\<rceil>\<^sub>p &&
  \<lceil>(prefix <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(NoAInterval given_data prefix (i + 1))\<rceil>\<^sub>p
  &&  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered_2)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))))))) \<or>
(
(\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j_id803::int. (((0 <= j_id803) & (j_id803 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id803 given_data 0)) & ((Znth j_id803 given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(NoAInterval given_data (n - suffix) (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_5_split_goal_1 :: "bool" where
  "solver_entail_wit_5_split_goal_1 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      (NoAInterval given_data (n - suffix) (i + 1))))"

abbreviation solver_entail_wit_6 :: "bool" where
  "solver_entail_wit_6 \<equiv>
    (
(\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      ((  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  EX filtered_2::(int list).
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id806::int. (((0 <= j_id806) & (j_id806 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id806 given_data 0)) & ((Znth j_id806 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered_2))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data n filtered_2)\<rceil>\<^sub>p &&
  \<lceil>(0 <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(k = (2 * suffix))\<rceil>\<^sub>p &&
  \<lceil>(prefix = (n - suffix))\<rceil>\<^sub>p &&
  \<lceil>(0 <= prefix)\<rceil>\<^sub>p &&
  \<lceil>(prefix <= n)\<rceil>\<^sub>p &&
  \<lceil>(NoAInterval given_data prefix n)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(MatchedSuffixPrefix filtered_2 given_data prefix (0::int))\<rceil>\<^sub>p
  &&  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered_2)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))))))) \<or>
(
(\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j_id807::int. (((0 <= j_id807) & (j_id807 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id807 given_data 0)) & ((Znth j_id807 given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MatchedSuffixPrefix filtered given_data (n - suffix) (0::int))\<rceil>\<^sub>p &&
  \<lceil>(NoAInterval given_data (n - suffix) n)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_6_split_goal_1 :: "bool" where
  "solver_entail_wit_6_split_goal_1 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data (n - suffix) (0::int))))"

abbreviation solver_entail_wit_6_split_goal_2 :: "bool" where
  "solver_entail_wit_6_split_goal_2 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      (NoAInterval given_data (n - suffix) n)))"

abbreviation solver_entail_wit_7 :: "bool" where
  "solver_entail_wit_7 \<equiv>
    (
(\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      (((Znth i filtered 0) = (Znth (prefix + i) (given_data @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      (i < suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  EX filtered_2::(int list).
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id811::int. (((0 <= j_id811) & (j_id811 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id811 given_data 0)) & ((Znth j_id811 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered_2))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data n filtered_2)\<rceil>\<^sub>p &&
  \<lceil>(0 <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(k = (2 * suffix))\<rceil>\<^sub>p &&
  \<lceil>(prefix = (n - suffix))\<rceil>\<^sub>p &&
  \<lceil>(0 <= prefix)\<rceil>\<^sub>p &&
  \<lceil>(prefix <= n)\<rceil>\<^sub>p &&
  \<lceil>(NoAInterval given_data prefix n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(MatchedSuffixPrefix filtered_2 given_data prefix (i + 1))\<rceil>\<^sub>p
  &&  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered_2)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))))))) \<or>
(
(\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      (((Znth i filtered 0) = (Znth (prefix + i) (given_data @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      (i < suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j_id812::int. (((0 <= j_id812) & (j_id812 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id812 given_data 0)) & ((Znth j_id812 given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(MatchedSuffixPrefix filtered given_data (n - suffix) (i + 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_entail_wit_7_split_goal_1 :: "bool" where
  "solver_entail_wit_7_split_goal_1 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      (((Znth i filtered 0) = (Znth (prefix + i) (given_data @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      (i < suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data (n - suffix) (i + 1))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int) (filtered_2::(int list)).
      ((k = (Zlength filtered_2)) \<longrightarrow>
      (i >= suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (replace_Znth prefix (0::int) (given_data @ ((0::int) # ([] :: int list))) :: (int list)))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))) |-- (  EX result::(int list).
  \<lceil>((1::int) = 1)\<rceil>\<^sub>p &&
  \<lceil>(Spec given_data (Some result :: ((int list) option)))\<rceil>\<^sub>p
  &&  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength result) + 1) (result @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength result) + 1) (100005::int))))))) \<or>
(
(\<forall> (given_data::(int list)) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int) (filtered_2::(int list)).
      ((k = (Zlength filtered_2)) \<longrightarrow>
      (i >= suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j_id815::int. (((0 <= j_id815) & (j_id815 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id815 given_data 0)) & ((Znth j_id815 given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (replace_Znth prefix (0::int) (given_data @ ((0::int) # ([] :: int list))) :: (int list)))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))) |-- (  EX result::(int list).
  \<lceil>(Spec given_data (Some result :: ((int list) option)))\<rceil>\<^sub>p
  &&  (CharArray.full out ((Zlength result) + 1) (result @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength result) + 1) (100005::int)))))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int) (filtered_2::(int list)).
      ((k = (Zlength filtered_2)) \<longrightarrow>
      ((Znth i filtered 0) ~= (Znth (prefix + i) (given_data @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      (i < suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))) |-- (  \<lceil>((0::int) = 0)\<rceil>\<^sub>p &&
  \<lceil>(Spec given_data (None :: ((int list) option)))\<rceil>\<^sub>p
  &&  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))))))) \<or>
(
(\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int) (filtered_2::(int list)).
      ((k = (Zlength filtered_2)) \<longrightarrow>
      ((Znth i filtered 0) ~= (Znth (prefix + i) (given_data @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      (i < suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j_id817::int. (((0 <= j_id817) & (j_id817 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id817 given_data 0)) & ((Znth j_id817 given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec given_data (None :: ((int list) option)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int) (filtered_2::(int list)).
      ((k = (Zlength filtered_2)) \<longrightarrow>
      ((Znth i filtered 0) ~= (Znth (prefix + i) (given_data @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      (i < suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      (Spec given_data (None :: ((int list) option)))))"

abbreviation solver_return_wit_3 :: "bool" where
  "solver_return_wit_3 \<equiv>
    (
(\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int) (filtered_2::(int list)).
      ((k = (Zlength filtered_2)) \<longrightarrow>
      ((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) = 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))) |-- (  \<lceil>((0::int) = 0)\<rceil>\<^sub>p &&
  \<lceil>(Spec given_data (None :: ((int list) option)))\<rceil>\<^sub>p
  &&  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))))))) \<or>
(
(\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int) (filtered_2::(int list)).
      ((k = (Zlength filtered_2)) \<longrightarrow>
      ((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) = 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j_id820::int. (((0 <= j_id820) & (j_id820 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id820 given_data 0)) & ((Znth j_id820 given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec given_data (None :: ((int list) option)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_3_split_goal_1 :: "bool" where
  "solver_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int) (filtered_2::(int list)).
      ((k = (Zlength filtered_2)) \<longrightarrow>
      ((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) = 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      (Spec given_data (None :: ((int list) option)))))"

abbreviation solver_return_wit_4 :: "bool" where
  "solver_return_wit_4 \<equiv>
    (
(\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int) (filtered_2::(int list)).
      ((k = (Zlength filtered_2)) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) ~= 0) \<longrightarrow>
      ((  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))) |-- (  \<lceil>((0::int) = 0)\<rceil>\<^sub>p &&
  \<lceil>(Spec given_data (None :: ((int list) option)))\<rceil>\<^sub>p
  &&  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))))))) \<or>
(
(\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (i::int) (k::int) (filtered_2::(int list)).
      ((k = (Zlength filtered_2)) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j_id823::int. (((0 <= j_id823) & (j_id823 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id823 given_data 0)) & ((Znth j_id823 given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) ~= 0) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec given_data (None :: ((int list) option)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_4_split_goal_1 :: "bool" where
  "solver_return_wit_4_split_goal_1 \<equiv>
    (\<forall> (given_data::(int list)) (filtered::(int list)) (n::int) (i::int) (k::int) (filtered_2::(int list)).
      ((k = (Zlength filtered_2)) \<longrightarrow>
      (i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) ~= 0) \<longrightarrow>
      (Spec given_data (None :: ((int list) option)))))"

abbreviation solver_partial_solve_wit_1 :: "bool" where
  "solver_partial_solve_wit_1 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int).
      ((1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (valid_string given_data) \<longrightarrow>
      ((string_length given_data :: int) = (Zlength given_data)) \<longrightarrow>
      ((string_length given_data :: int) < INT_MAX) \<longrightarrow>
      ((  (store_string given given_data)
  ** (CharArray.undef_full out ((string_length given_data :: int) + 1))
  ** (CharArray.undef_seg out ((string_length given_data :: int) + 1) (100005::int))
  ** (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))) |-- (  \<lceil>(valid_string given_data)\<rceil>\<^sub>p &&
  \<lceil>((string_length given_data :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id826::int. (((0 <= j_id826) & (j_id826 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id826 given_data 0)) & ((Znth j_id826 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(valid_string given_data)\<rceil>\<^sub>p &&
  \<lceil>((string_length given_data :: int) = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((string_length given_data :: int) < INT_MAX)\<rceil>\<^sub>p
  &&  (CharArray.undef_full out ((string_length given_data :: int) + 1))
  ** (store_string given given_data)
  ** (CharArray.undef_seg out ((string_length given_data :: int) + 1) (100005::int))
  ** (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))))))"

abbreviation solver_partial_solve_wit_2 :: "bool" where
  "solver_partial_solve_wit_2 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int).
      ((1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (valid_string given_data) \<longrightarrow>
      ((string_length given_data :: int) = (Zlength given_data)) \<longrightarrow>
      ((string_length given_data :: int) < INT_MAX) \<longrightarrow>
      ((  (store_string out given_data)
  ** (store_string given given_data)
  ** (CharArray.undef_seg out ((string_length given_data :: int) + 1) (100005::int))
  ** (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))) |-- (  \<lceil>(valid_string given_data)\<rceil>\<^sub>p &&
  \<lceil>((string_length given_data :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id828::int. (((0 <= j_id828) & (j_id828 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id828 given_data 0)) & ((Znth j_id828 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(valid_string given_data)\<rceil>\<^sub>p &&
  \<lceil>((string_length given_data :: int) = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((string_length given_data :: int) < INT_MAX)\<rceil>\<^sub>p
  &&  (store_string out given_data)
  ** (CharArray.full given ((string_length given_data :: int) + 1) (c_string given_data :: (int list)))
  ** (CharArray.undef_seg out ((string_length given_data :: int) + 1) (100005::int))
  ** (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))))))"

abbreviation solver_partial_solve_wit_3 :: "bool" where
  "solver_partial_solve_wit_3 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id830::int. (((0 <= j_id830) & (j_id830 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id830 given_data 0)) & ((Znth j_id830 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= i)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data i filtered)\<rceil>\<^sub>p
  &&  (store_char (out + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (given_data @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i out i (0::int) ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))))))"

abbreviation solver_partial_solve_wit_4 :: "bool" where
  "solver_partial_solve_wit_4 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id832::int. (((0 <= j_id832) & (j_id832 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id832 given_data 0)) & ((Znth j_id832 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= i)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data i filtered)\<rceil>\<^sub>p
  &&  (store_char (out + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (given_data @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i out i (0::int) ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))))))"

abbreviation solver_partial_solve_wit_5 :: "bool" where
  "solver_partial_solve_wit_5 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) ~= 97)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id834::int. (((0 <= j_id834) & (j_id834 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id834 given_data 0)) & ((Znth j_id834 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= i)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data i filtered)\<rceil>\<^sub>p
  &&  (undef_store_char ((cenv_variable_address qcp_selected_env ''stripped'') + (k * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') (k + 1) (100005::int))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)))))"

abbreviation solver_partial_solve_wit_6 :: "bool" where
  "solver_partial_solve_wit_6 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (i::int) (k::int).
      ((i >= n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= i) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data i filtered) \<longrightarrow>
      ((k AND 1) ~= 0) \<longrightarrow>
      ((  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(i >= n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id836::int. (((0 <= j_id836) & (j_id836 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id836 given_data 0)) & ((Znth j_id836 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= i)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data i filtered)\<rceil>\<^sub>p &&
  \<lceil>((k AND 1) ~= 0)\<rceil>\<^sub>p
  &&  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))))))"

abbreviation solver_partial_solve_wit_7 :: "bool" where
  "solver_partial_solve_wit_7 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      ((i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      ((  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id838::int. (((0 <= j_id838) & (j_id838 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id838 given_data 0)) & ((Znth j_id838 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data n filtered)\<rceil>\<^sub>p &&
  \<lceil>(0 <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(k = (2 * suffix))\<rceil>\<^sub>p &&
  \<lceil>(prefix = (n - suffix))\<rceil>\<^sub>p &&
  \<lceil>(0 <= prefix)\<rceil>\<^sub>p &&
  \<lceil>(prefix <= n)\<rceil>\<^sub>p &&
  \<lceil>(prefix <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(NoAInterval given_data prefix i)\<rceil>\<^sub>p
  &&  (store_char (out + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i (given_data @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i out i (0::int) ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))))))"

abbreviation solver_partial_solve_wit_8 :: "bool" where
  "solver_partial_solve_wit_8 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      (((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) = 97) \<longrightarrow>
      (i < n) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (prefix <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (NoAInterval given_data prefix i) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>((Znth i (given_data @ ((0::int) # ([] :: int list))) 0) = 97)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id840::int. (((0 <= j_id840) & (j_id840 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id840 given_data 0)) & ((Znth j_id840 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data n filtered)\<rceil>\<^sub>p &&
  \<lceil>(0 <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(k = (2 * suffix))\<rceil>\<^sub>p &&
  \<lceil>(prefix = (n - suffix))\<rceil>\<^sub>p &&
  \<lceil>(0 <= prefix)\<rceil>\<^sub>p &&
  \<lceil>(prefix <= n)\<rceil>\<^sub>p &&
  \<lceil>(prefix <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(NoAInterval given_data prefix i)\<rceil>\<^sub>p
  &&  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))))))"

abbreviation solver_partial_solve_wit_9 :: "bool" where
  "solver_partial_solve_wit_9 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      ((i < suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(i < suffix)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id842::int. (((0 <= j_id842) & (j_id842 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id842 given_data 0)) & ((Znth j_id842 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data n filtered)\<rceil>\<^sub>p &&
  \<lceil>(0 <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(k = (2 * suffix))\<rceil>\<^sub>p &&
  \<lceil>(prefix = (n - suffix))\<rceil>\<^sub>p &&
  \<lceil>(0 <= prefix)\<rceil>\<^sub>p &&
  \<lceil>(prefix <= n)\<rceil>\<^sub>p &&
  \<lceil>(NoAInterval given_data prefix n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(MatchedSuffixPrefix filtered given_data prefix i)\<rceil>\<^sub>p
  &&  (store_char ((cenv_variable_address qcp_selected_env ''stripped'') + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i filtered 0))
  ** (CharArray.missing_i (cenv_variable_address qcp_selected_env ''stripped'') i (0::int) k filtered)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))))))"

abbreviation solver_partial_solve_wit_10 :: "bool" where
  "solver_partial_solve_wit_10 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      ((i < suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(i < suffix)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id844::int. (((0 <= j_id844) & (j_id844 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id844 given_data 0)) & ((Znth j_id844 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data n filtered)\<rceil>\<^sub>p &&
  \<lceil>(0 <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(k = (2 * suffix))\<rceil>\<^sub>p &&
  \<lceil>(prefix = (n - suffix))\<rceil>\<^sub>p &&
  \<lceil>(0 <= prefix)\<rceil>\<^sub>p &&
  \<lceil>(prefix <= n)\<rceil>\<^sub>p &&
  \<lceil>(NoAInterval given_data prefix n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(MatchedSuffixPrefix filtered given_data prefix i)\<rceil>\<^sub>p
  &&  (store_char (out + ((prefix + i) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth (prefix + i) (given_data @ ((0::int) # ([] :: int list))) 0))
  ** (CharArray.missing_i out (prefix + i) (0::int) ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))))))"

abbreviation solver_partial_solve_wit_11 :: "bool" where
  "solver_partial_solve_wit_11 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      (((Znth i filtered 0) ~= (Znth (prefix + i) (given_data @ ((0::int) # ([] :: int list))) 0)) \<longrightarrow>
      (i < suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>((Znth i filtered 0) ~= (Znth (prefix + i) (given_data @ ((0::int) # ([] :: int list))) 0))\<rceil>\<^sub>p &&
  \<lceil>(i < suffix)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id846::int. (((0 <= j_id846) & (j_id846 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id846 given_data 0)) & ((Znth j_id846 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data n filtered)\<rceil>\<^sub>p &&
  \<lceil>(0 <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(k = (2 * suffix))\<rceil>\<^sub>p &&
  \<lceil>(prefix = (n - suffix))\<rceil>\<^sub>p &&
  \<lceil>(0 <= prefix)\<rceil>\<^sub>p &&
  \<lceil>(prefix <= n)\<rceil>\<^sub>p &&
  \<lceil>(NoAInterval given_data prefix n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(MatchedSuffixPrefix filtered given_data prefix i)\<rceil>\<^sub>p
  &&  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))))))"

abbreviation solver_partial_solve_wit_12 :: "bool" where
  "solver_partial_solve_wit_12 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      ((i >= suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full out ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(i >= suffix)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id848::int. (((0 <= j_id848) & (j_id848 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id848 given_data 0)) & ((Znth j_id848 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data n filtered)\<rceil>\<^sub>p &&
  \<lceil>(0 <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(k = (2 * suffix))\<rceil>\<^sub>p &&
  \<lceil>(prefix = (n - suffix))\<rceil>\<^sub>p &&
  \<lceil>(0 <= prefix)\<rceil>\<^sub>p &&
  \<lceil>(prefix <= n)\<rceil>\<^sub>p &&
  \<lceil>(NoAInterval given_data prefix n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(MatchedSuffixPrefix filtered given_data prefix i)\<rceil>\<^sub>p
  &&  (undef_store_char (out + (prefix * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.missing_i out prefix (0::int) ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))))))"

abbreviation solver_partial_solve_wit_13 :: "bool" where
  "solver_partial_solve_wit_13 \<equiv>
    (\<forall> (given_data::(int list)) (given::int) (out::int) (filtered::(int list)) (n::int) (k::int) (suffix::int) (prefix::int) (i::int).
      ((i >= suffix) \<longrightarrow>
      (n = (Zlength given_data)) \<longrightarrow>
      (1 <= (Zlength given_data)) \<longrightarrow>
      ((Zlength given_data) <= 100000) \<longrightarrow>
      (\<forall> j::int. (((0 <= j) & (j < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j given_data 0)) & ((Znth j given_data 0) <= 122)))) \<longrightarrow>
      (0 <= k) \<longrightarrow>
      (k <= n) \<longrightarrow>
      (k = (Zlength filtered)) \<longrightarrow>
      (FilteredPrefix given_data n filtered) \<longrightarrow>
      (0 <= suffix) \<longrightarrow>
      (k = (2 * suffix)) \<longrightarrow>
      (prefix = (n - suffix)) \<longrightarrow>
      (0 <= prefix) \<longrightarrow>
      (prefix <= n) \<longrightarrow>
      (NoAInterval given_data prefix n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= suffix) \<longrightarrow>
      (MatchedSuffixPrefix filtered given_data prefix i) \<longrightarrow>
      ((  (CharArray.full out ((Zlength given_data) + 1) (replace_Znth prefix (0::int) (given_data @ ((0::int) # ([] :: int list))) :: (int list)))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))
  ** (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  \<lceil>(i >= suffix)\<rceil>\<^sub>p &&
  \<lceil>(n = (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>(1 <= (Zlength given_data))\<rceil>\<^sub>p &&
  \<lceil>((Zlength given_data) <= 100000)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> j_id850::int. (((0 <= j_id850) & (j_id850 < (Zlength given_data))) \<longrightarrow> ((97 <= (Znth j_id850 given_data 0)) & ((Znth j_id850 given_data 0) <= 122))))\<rceil>\<^sub>p &&
  \<lceil>(0 <= k)\<rceil>\<^sub>p &&
  \<lceil>(k <= n)\<rceil>\<^sub>p &&
  \<lceil>(k = (Zlength filtered))\<rceil>\<^sub>p &&
  \<lceil>(FilteredPrefix given_data n filtered)\<rceil>\<^sub>p &&
  \<lceil>(0 <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(k = (2 * suffix))\<rceil>\<^sub>p &&
  \<lceil>(prefix = (n - suffix))\<rceil>\<^sub>p &&
  \<lceil>(0 <= prefix)\<rceil>\<^sub>p &&
  \<lceil>(prefix <= n)\<rceil>\<^sub>p &&
  \<lceil>(NoAInterval given_data prefix n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= suffix)\<rceil>\<^sub>p &&
  \<lceil>(MatchedSuffixPrefix filtered given_data prefix i)\<rceil>\<^sub>p
  &&  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))
  ** (CharArray.full out ((Zlength given_data) + 1) (replace_Znth prefix (0::int) (given_data @ ((0::int) # ([] :: int list))) :: (int list)))
  ** (CharArray.full given ((Zlength given_data) + 1) (given_data @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg out ((Zlength given_data) + 1) (100005::int))))))"

abbreviation solver_which_implies_wit_1 :: "bool" where
  "solver_which_implies_wit_1 \<equiv>
    (
(\<forall> (filtered::(int list)) (k::int).
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  EX filtered_2::(int list).
  \<lceil>(k = (Zlength filtered_2))\<rceil>\<^sub>p
  &&  (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int)))))) \<or>
(
(\<forall> (filtered::(int list)) (k::int).
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  EX filtered_2::(int list).
  \<lceil>(k = (Zlength filtered_2))\<rceil>\<^sub>p
  &&  (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))))))"

abbreviation solver_which_implies_wit_2 :: "bool" where
  "solver_which_implies_wit_2 \<equiv>
    (
(\<forall> (filtered::(int list)) (k::int).
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  EX filtered_2::(int list).
  \<lceil>(k = (Zlength filtered_2))\<rceil>\<^sub>p
  &&  (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int)))))) \<or>
(
(\<forall> (filtered::(int list)) (k::int).
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  EX filtered_2::(int list).
  \<lceil>(k = (Zlength filtered_2))\<rceil>\<^sub>p
  &&  (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))))))"

abbreviation solver_which_implies_wit_3 :: "bool" where
  "solver_which_implies_wit_3 \<equiv>
    (
(\<forall> (filtered::(int list)) (k::int).
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  EX filtered_2::(int list).
  \<lceil>(k = (Zlength filtered_2))\<rceil>\<^sub>p
  &&  (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int)))))) \<or>
(
(\<forall> (filtered::(int list)) (k::int).
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  EX filtered_2::(int list).
  \<lceil>(k = (Zlength filtered_2))\<rceil>\<^sub>p
  &&  (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))))))"

abbreviation solver_which_implies_wit_4 :: "bool" where
  "solver_which_implies_wit_4 \<equiv>
    (
(\<forall> (filtered::(int list)) (k::int).
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  EX filtered_2::(int list).
  \<lceil>(k = (Zlength filtered_2))\<rceil>\<^sub>p
  &&  (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int)))))) \<or>
(
(\<forall> (filtered::(int list)) (k::int).
      ((  (CharArray.full (cenv_variable_address qcp_selected_env ''stripped'') k filtered)
  ** (CharArray.undef_seg (cenv_variable_address qcp_selected_env ''stripped'') k (100005::int))) |-- (  EX filtered_2::(int list).
  \<lceil>(k = (Zlength filtered_2))\<rceil>\<^sub>p
  &&  (CharArray.undef_full (cenv_variable_address qcp_selected_env ''stripped'') (100005::int))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "None", "Some", "Spec", "replace_Znth", "MatchedSuffixPrefix", "NoAInterval", "FilteredPrefix", "CharArray.undef_full", "CharArray.undef_seg", "INT_MAX", "Stdlib_StringLib.valid_string", "Zlength", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P018_1146B_hate_a_goal_Operations  + qcp_strategy_1: string_strategy_goal.string_Strategy_Correct 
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
  and proof_of_solver_entail_wit_1: "solver_entail_wit_1"
  and proof_of_solver_entail_wit_2: "solver_entail_wit_2"
  and proof_of_solver_entail_wit_3_1: "solver_entail_wit_3_1"
  and proof_of_solver_entail_wit_3_2: "solver_entail_wit_3_2"
  and proof_of_solver_entail_wit_4: "solver_entail_wit_4"
  and proof_of_solver_entail_wit_5: "solver_entail_wit_5"
  and proof_of_solver_entail_wit_6: "solver_entail_wit_6"
  and proof_of_solver_entail_wit_7: "solver_entail_wit_7"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"
  and proof_of_solver_return_wit_3: "solver_return_wit_3"
  and proof_of_solver_return_wit_4: "solver_return_wit_4"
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
  and proof_of_solver_which_implies_wit_1: "solver_which_implies_wit_1"
  and proof_of_solver_which_implies_wit_2: "solver_which_implies_wit_2"
  and proof_of_solver_which_implies_wit_3: "solver_which_implies_wit_3"
  and proof_of_solver_which_implies_wit_4: "solver_which_implies_wit_4"

end
