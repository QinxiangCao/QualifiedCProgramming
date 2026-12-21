theory memchr_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_string.Stdlib_StringLib" "Strategy_string.string_strategy_goal" "memchr_c_program"
begin

named_theorems memchr_goal_vc_proofs "Primary VC proofs"

locale memchr_goal_Operations = QCP32BE_Operations  + CEnv memchr_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> memchr_c_program.ProgramCEnv"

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
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id630::int. (((0 <= k_id630) & (k_id630 < 0)) \<longrightarrow> ((Znth k_id630 bytes (0::int) :: int) ~= c)))\<rceil>\<^sub>p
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
  \<lceil>(\<forall> k_id633::int. (((0 <= k_id633) & (k_id633 < (i + 1))) \<longrightarrow> ((Znth k_id633 bytes (0::int) :: int) ~= c)))\<rceil>\<^sub>p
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
      (\<forall> k_id635::int. (((0 <= k_id635) & (k_id635 < i)) \<longrightarrow> ((Znth k_id635 bytes (0::int) :: int) ~= c))) \<longrightarrow>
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
      (\<forall> k_id638::int. (((0 <= k_id638) & (k_id638 < i)) \<longrightarrow> ((Znth k_id638 bytes (0::int) :: int) ~= c))) \<longrightarrow>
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
  \<lceil>(\<forall> k_id641::int. (((0 <= k_id641) & (k_id641 < i)) \<longrightarrow> ((Znth k_id641 bytes (0::int) :: int) ~= c)))\<rceil>\<^sub>p
  &&  (store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i bytes 0))
  ** (CharArray.missing_i s i (0::int) n bytes)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.missing_i", "memchr_result", "Znth", "INT_MAX", "Zlength", "all_ascii", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + memchr_goal_Operations  + qcp_strategy_1: string_strategy_goal.string_Strategy_Correct 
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

end
