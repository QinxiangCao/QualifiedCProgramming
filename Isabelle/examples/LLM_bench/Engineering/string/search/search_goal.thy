theory search_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_string.Stdlib_StringLib" "Strategy_string.string_strategy_goal" "search_c_program"
begin

named_theorems search_goal_vc_proofs "Primary VC proofs"

locale search_goal_Operations = QCP32BE_Operations  + CEnv search_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> search_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

abbreviation memchr_safety_wit_1 :: "bool" where
  "memchr_safety_wit_1 \<equiv>
    (\<forall> (bytes::(int list)) (s::int) (c::int) (n::int).
      ((all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full s n bytes)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation memchr_safety_wit_2 :: "bool" where
  "memchr_safety_wit_2 \<equiv>
    (\<forall> (bytes::(int list)) (s::int) (c::int) (n::int) (i::int).
      (((Znth i bytes 0) ~= c) \<longrightarrow>
      (i < n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k bytes (0::int) :: int) ~= c))) \<longrightarrow>
      ((  (CharArray.full s n bytes)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation memchr_safety_wit_3 :: "bool" where
  "memchr_safety_wit_3 \<equiv>
    (\<forall> (bytes::(int list)) (s::int) (c::int) (n::int) (i::int).
      (((Znth i bytes 0) ~= c) \<longrightarrow>
      (i < n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k bytes (0::int) :: int) ~= c))) \<longrightarrow>
      ((  (CharArray.full s n bytes)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation memchr_safety_wit_4 :: "bool" where
  "memchr_safety_wit_4 \<equiv>
    (\<forall> (bytes::(int list)) (s::int) (c::int) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k bytes (0::int) :: int) ~= c))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full s n bytes)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation memchr_entail_wit_1 :: "bool" where
  "memchr_entail_wit_1 \<equiv>
    (
(\<forall> (bytes::(int list)) (s::int) (c::int) (n::int).
      ((all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  (CharArray.full s n bytes)) |-- (  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= c)\<rceil>\<^sub>p &&
  \<lceil>(c <= 127)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k bytes (0::int) :: int) ~= c)))\<rceil>\<^sub>p
  &&  (CharArray.full s n bytes)))))) \<or>
(
(\<forall> (bytes::(int list)) (c::int) (n::int).
      ((all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id644::int. (((0 <= k_id644) & (k_id644 < 0)) \<longrightarrow> ((Znth k_id644 bytes (0::int) :: int) ~= c)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation memchr_entail_wit_1_split_goal_1 :: "bool" where
  "memchr_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (bytes::(int list)) (c::int) (n::int).
      ((all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k bytes (0::int) :: int) ~= c)))))"

abbreviation memchr_entail_wit_2 :: "bool" where
  "memchr_entail_wit_2 \<equiv>
    (\<forall> (bytes::(int list)) (s::int) (c::int) (n::int) (i::int).
      (((Znth i bytes 0) ~= c) \<longrightarrow>
      (i < n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k bytes (0::int) :: int) ~= c))) \<longrightarrow>
      ((  (CharArray.full s n bytes)) |-- (  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= c)\<rceil>\<^sub>p &&
  \<lceil>(c <= 127)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id647::int. (((0 <= k_id647) & (k_id647 < (i + 1))) \<longrightarrow> ((Znth k_id647 bytes (0::int) :: int) ~= c)))\<rceil>\<^sub>p
  &&  (CharArray.full s n bytes)))))"

abbreviation memchr_return_wit_1 :: "bool" where
  "memchr_return_wit_1 \<equiv>
    (
(\<forall> (bytes::(int list)) (s::int) (c::int) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k bytes (0::int) :: int) ~= c))) \<longrightarrow>
      ((  (CharArray.full s n bytes)) |-- (  \<lceil>(memchr_result bytes c n (0::int) s)\<rceil>\<^sub>p
  &&  (CharArray.full s n bytes)))))) \<or>
(
(\<forall> (bytes::(int list)) (s::int) (c::int) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id649::int. (((0 <= k_id649) & (k_id649 < i)) \<longrightarrow> ((Znth k_id649 bytes (0::int) :: int) ~= c))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(memchr_result bytes c n (0::int) s)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation memchr_return_wit_1_split_goal_1 :: "bool" where
  "memchr_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (bytes::(int list)) (s::int) (c::int) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k bytes (0::int) :: int) ~= c))) \<longrightarrow>
      (memchr_result bytes c n (0::int) s)))"

abbreviation memchr_return_wit_2 :: "bool" where
  "memchr_return_wit_2 \<equiv>
    (
(\<forall> (bytes::(int list)) (s::int) (c::int) (n::int) (i::int).
      (((Znth i bytes 0) = c) \<longrightarrow>
      (i < n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k bytes (0::int) :: int) ~= c))) \<longrightarrow>
      ((  (CharArray.full s n bytes)) |-- (  \<lceil>(memchr_result bytes c n (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) s)\<rceil>\<^sub>p
  &&  (CharArray.full s n bytes)))))) \<or>
(
(\<forall> (bytes::(int list)) (s::int) (c::int) (n::int) (i::int).
      (((Znth i bytes 0) = c) \<longrightarrow>
      (i < n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k_id652::int. (((0 <= k_id652) & (k_id652 < i)) \<longrightarrow> ((Znth k_id652 bytes (0::int) :: int) ~= c))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(memchr_result bytes c n (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) s)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation memchr_return_wit_2_split_goal_1 :: "bool" where
  "memchr_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (bytes::(int list)) (s::int) (c::int) (n::int) (i::int).
      (((Znth i bytes 0) = c) \<longrightarrow>
      (i < n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k bytes (0::int) :: int) ~= c))) \<longrightarrow>
      (memchr_result bytes c n (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) s)))"

abbreviation memchr_partial_solve_wit_1 :: "bool" where
  "memchr_partial_solve_wit_1 \<equiv>
    (\<forall> (bytes::(int list)) (s::int) (c::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k bytes (0::int) :: int) ~= c))) \<longrightarrow>
      ((  (CharArray.full s n bytes)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= c)\<rceil>\<^sub>p &&
  \<lceil>(c <= 127)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id655::int. (((0 <= k_id655) & (k_id655 < i)) \<longrightarrow> ((Znth k_id655 bytes (0::int) :: int) ~= c)))\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i bytes 0))
  ** (CharArray.missing_i s i (0::int) n bytes)))))"

abbreviation strchr_safety_wit_1 :: "bool" where
  "strchr_safety_wit_1 \<equiv>
    (\<forall> (str::(int list)) (s::int) (c::int).
      ((valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** (store_string s str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strchr_safety_wit_2 :: "bool" where
  "strchr_safety_wit_2 \<equiv>
    (\<forall> (str::(int list)) (s::int) (c::int) (i::int).
      ((valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** (store_string s str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strchr_safety_wit_3 :: "bool" where
  "strchr_safety_wit_3 \<equiv>
    (\<forall> (str::(int list)) (s::int) (c::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= c) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** (store_string s str)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation strchr_safety_wit_4 :: "bool" where
  "strchr_safety_wit_4 \<equiv>
    (\<forall> (str::(int list)) (s::int) (c::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= c) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** (store_string s str)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation strchr_safety_wit_5 :: "bool" where
  "strchr_safety_wit_5 \<equiv>
    (\<forall> (str::(int list)) (s::int) (c::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** (store_string s str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strchr_safety_wit_6 :: "bool" where
  "strchr_safety_wit_6 \<equiv>
    (\<forall> (str::(int list)) (s::int) (c::int) (i::int).
      ((c ~= 0) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** (store_string s str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strchr_entail_wit_1 :: "bool" where
  "strchr_entail_wit_1 \<equiv>
    (
(\<forall> (str::(int list)) (s::int) (c::int).
      ((valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      ((  (store_string s str)) |-- (  \<lceil>(valid_string str)\<rceil>\<^sub>p &&
  \<lceil>(0 <= c)\<rceil>\<^sub>p &&
  \<lceil>(c <= 127)\<rceil>\<^sub>p &&
  \<lceil>((string_length str :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c)))\<rceil>\<^sub>p
  &&  (store_string s str)))))) \<or>
(
(\<forall> (str::(int list)) (c::int).
      ((valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id662::int. (((0 <= k_id662) & (k_id662 < 0)) \<longrightarrow> ((Znth k_id662 str (0::int) :: int) ~= c)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length str :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strchr_entail_wit_1_split_goal_1 :: "bool" where
  "strchr_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (str::(int list)) (c::int).
      ((valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c)))))"

abbreviation strchr_entail_wit_1_split_goal_2 :: "bool" where
  "strchr_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (str::(int list)) (c::int).
      ((valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= (string_length str :: int))))"

abbreviation strchr_entail_wit_2 :: "bool" where
  "strchr_entail_wit_2 \<equiv>
    (
(\<forall> (str::(int list)) (s::int) (c::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= c) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c))) \<longrightarrow>
      ((  (store_string s str)) |-- (  \<lceil>(valid_string str)\<rceil>\<^sub>p &&
  \<lceil>(0 <= c)\<rceil>\<^sub>p &&
  \<lceil>(c <= 127)\<rceil>\<^sub>p &&
  \<lceil>((string_length str :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id665::int. (((0 <= k_id665) & (k_id665 < (i + 1))) \<longrightarrow> ((Znth k_id665 str (0::int) :: int) ~= c)))\<rceil>\<^sub>p
  &&  (store_string s str)))))) \<or>
(
(\<forall> (str::(int list)) (c::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= c) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k_id666::int. (((0 <= k_id666) & (k_id666 < i)) \<longrightarrow> ((Znth k_id666 str (0::int) :: int) ~= c))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id667::int. (((0 <= k_id667) & (k_id667 < (i + 1))) \<longrightarrow> ((Znth k_id667 str (0::int) :: int) ~= c)))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length str :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strchr_entail_wit_2_split_goal_1 :: "bool" where
  "strchr_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (str::(int list)) (c::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= c) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c))) \<longrightarrow>
      (\<forall> k_id669::int. (((0 <= k_id669) & (k_id669 < (i + 1))) \<longrightarrow> ((Znth k_id669 str (0::int) :: int) ~= c)))))"

abbreviation strchr_entail_wit_2_split_goal_2 :: "bool" where
  "strchr_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (str::(int list)) (c::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) ~= c) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c))) \<longrightarrow>
      ((i + 1) <= (string_length str :: int))))"

abbreviation strchr_return_wit_1 :: "bool" where
  "strchr_return_wit_1 \<equiv>
    (
(\<forall> (str::(int list)) (s::int) (c::int) (i::int).
      ((c ~= 0) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c))) \<longrightarrow>
      ((  (store_string s str)) |-- (  \<lceil>(strchr_result str c (0::int) s)\<rceil>\<^sub>p
  &&  (store_string s str)))))) \<or>
(
(\<forall> (str::(int list)) (s::int) (c::int) (i::int).
      ((c ~= 0) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k_id672::int. (((0 <= k_id672) & (k_id672 < i)) \<longrightarrow> ((Znth k_id672 str (0::int) :: int) ~= c))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(strchr_result str c (0::int) s)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strchr_return_wit_1_split_goal_1 :: "bool" where
  "strchr_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (str::(int list)) (s::int) (c::int) (i::int).
      ((c ~= 0) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c))) \<longrightarrow>
      (strchr_result str c (0::int) s)))"

abbreviation strchr_return_wit_2 :: "bool" where
  "strchr_return_wit_2 \<equiv>
    (
(\<forall> (str::(int list)) (s::int) (c::int) (i::int).
      ((c = 0) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c))) \<longrightarrow>
      ((  (store_string s str)) |-- (  \<lceil>(strchr_result str c (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) s)\<rceil>\<^sub>p
  &&  (store_string s str)))))) \<or>
(
(\<forall> (str::(int list)) (s::int) (c::int) (i::int).
      ((c = 0) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k_id675::int. (((0 <= k_id675) & (k_id675 < i)) \<longrightarrow> ((Znth k_id675 str (0::int) :: int) ~= c))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(strchr_result str (0::int) (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) s)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strchr_return_wit_2_split_goal_1 :: "bool" where
  "strchr_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (str::(int list)) (s::int) (c::int) (i::int).
      ((c = 0) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c))) \<longrightarrow>
      (strchr_result str (0::int) (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) s)))"

abbreviation strchr_return_wit_3 :: "bool" where
  "strchr_return_wit_3 \<equiv>
    (
(\<forall> (str::(int list)) (s::int) (c::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) = c) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c))) \<longrightarrow>
      ((  (store_string s str)) |-- (  \<lceil>(strchr_result str c (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) s)\<rceil>\<^sub>p
  &&  (store_string s str)))))) \<or>
(
(\<forall> (str::(int list)) (s::int) (c::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) = c) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k_id678::int. (((0 <= k_id678) & (k_id678 < i)) \<longrightarrow> ((Znth k_id678 str (0::int) :: int) ~= c))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(strchr_result str c (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) s)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strchr_return_wit_3_split_goal_1 :: "bool" where
  "strchr_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (str::(int list)) (s::int) (c::int) (i::int).
      (((Znth i (c_string str :: (int list)) 0) = c) \<longrightarrow>
      ((Znth i (c_string str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string str) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((string_length str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k str (0::int) :: int) ~= c))) \<longrightarrow>
      (strchr_result str c (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) s)))"

ML_val \<open>Printer_External_Syntax.check @{context} ["strchr_result", "Stdlib_StringLib.valid_string", "CharArray.missing_i", "memchr_result", "Znth", "INT_MAX", "Zlength", "all_ascii", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + search_goal_Operations  + qcp_strategy_1: string_strategy_goal.string_Strategy_Correct 
+
  assumes proof_of_memchr_safety_wit_1: "memchr_safety_wit_1"
  and proof_of_memchr_safety_wit_2: "memchr_safety_wit_2"
  and proof_of_memchr_safety_wit_3: "memchr_safety_wit_3"
  and proof_of_memchr_safety_wit_4: "memchr_safety_wit_4"
  and proof_of_memchr_entail_wit_1: "memchr_entail_wit_1"
  and proof_of_memchr_entail_wit_2: "memchr_entail_wit_2"
  and proof_of_memchr_return_wit_1: "memchr_return_wit_1"
  and proof_of_memchr_return_wit_2: "memchr_return_wit_2"
  and proof_of_memchr_partial_solve_wit_1: "memchr_partial_solve_wit_1"
  and proof_of_strchr_safety_wit_1: "strchr_safety_wit_1"
  and proof_of_strchr_safety_wit_2: "strchr_safety_wit_2"
  and proof_of_strchr_safety_wit_3: "strchr_safety_wit_3"
  and proof_of_strchr_safety_wit_4: "strchr_safety_wit_4"
  and proof_of_strchr_safety_wit_5: "strchr_safety_wit_5"
  and proof_of_strchr_safety_wit_6: "strchr_safety_wit_6"
  and proof_of_strchr_entail_wit_1: "strchr_entail_wit_1"
  and proof_of_strchr_entail_wit_2: "strchr_entail_wit_2"
  and proof_of_strchr_return_wit_1: "strchr_return_wit_1"
  and proof_of_strchr_return_wit_2: "strchr_return_wit_2"
  and proof_of_strchr_return_wit_3: "strchr_return_wit_3"

end
