theory memory_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_string.Stdlib_StringLib" "Strategy_string.string_strategy_goal" "memory_c_program"
begin

named_theorems memory_goal_vc_proofs "Primary VC proofs"

locale memory_goal_Operations = QCP32BE_Operations  + CEnv memory_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> memory_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

abbreviation memcpy_safety_wit_1 :: "bool" where
  "memcpy_safety_wit_1 \<equiv>
    (\<forall> (bytes::(int list)) (dest::int) (src::int) (n::int).
      ((all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_full dest n)
  ** (CharArray.full src n bytes)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation memcpy_safety_wit_2 :: "bool" where
  "memcpy_safety_wit_2 \<equiv>
    (\<forall> (bytes::(int list)) (dest::int) (src::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  (CharArray.full dest (i + 1) ((sublist (0::int) i bytes :: (int list)) @ ((Znth i bytes 0) # ([] :: int list))))
  ** (CharArray.undef_seg dest (i + 1) n)
  ** (CharArray.full src n bytes)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation memcpy_safety_wit_3 :: "bool" where
  "memcpy_safety_wit_3 \<equiv>
    (\<forall> (bytes::(int list)) (dest::int) (src::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  (CharArray.full dest (i + 1) ((sublist (0::int) i bytes :: (int list)) @ ((Znth i bytes 0) # ([] :: int list))))
  ** (CharArray.undef_seg dest (i + 1) n)
  ** (CharArray.full src n bytes)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation memcpy_entail_wit_1 :: "bool" where
  "memcpy_entail_wit_1 \<equiv>
    (
(\<forall> (bytes::(int list)) (dest::int) (src::int) (n::int).
      ((all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  (CharArray.undef_full dest n)
  ** (CharArray.full src n bytes)) |-- (  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p
  &&  (CharArray.full dest (0::int) (sublist (0::int) (0::int) bytes :: (int list)))
  ** (CharArray.undef_seg dest (0::int) n)
  ** (CharArray.full src n bytes)))))) \<or>
(
(\<forall> (bytes::(int list)) (n::int).
      ((all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((sublist (0::int) (0::int) bytes :: (int list)) = ([] :: int list))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation memcpy_entail_wit_1_split_goal_1 :: "bool" where
  "memcpy_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (bytes::(int list)) (n::int).
      ((all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((sublist (0::int) (0::int) bytes :: (int list)) = ([] :: int list))))"

abbreviation memcpy_entail_wit_2 :: "bool" where
  "memcpy_entail_wit_2 \<equiv>
    (
(\<forall> (bytes::(int list)) (dest::int) (src::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  (CharArray.full dest (i + 1) ((sublist (0::int) i bytes :: (int list)) @ ((Znth i bytes 0) # ([] :: int list))))
  ** (CharArray.undef_seg dest (i + 1) n)
  ** (CharArray.full src n bytes)) |-- (  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p
  &&  (CharArray.full dest (i + 1) (sublist (0::int) (i + 1) bytes :: (int list)))
  ** (CharArray.undef_seg dest (i + 1) n)
  ** (CharArray.full src n bytes)))))) \<or>
(
(\<forall> (bytes::(int list)) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((sublist (0::int) i bytes :: (int list)) @ ((Znth i bytes 0) # ([] :: int list))) = (sublist (0::int) (i + 1) bytes :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation memcpy_entail_wit_2_split_goal_1 :: "bool" where
  "memcpy_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (bytes::(int list)) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (((sublist (0::int) i bytes :: (int list)) @ ((Znth i bytes 0) # ([] :: int list))) = (sublist (0::int) (i + 1) bytes :: (int list)))))"

abbreviation memcpy_return_wit_1 :: "bool" where
  "memcpy_return_wit_1 \<equiv>
    (
(\<forall> (bytes::(int list)) (dest::int) (src::int) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  (CharArray.full dest i (sublist (0::int) i bytes :: (int list)))
  ** (CharArray.undef_seg dest i n)
  ** (CharArray.full src n bytes)) |-- (  \<lceil>(dest = dest)\<rceil>\<^sub>p
  &&  (CharArray.full dest n bytes)
  ** (CharArray.full src n bytes)))))) \<or>
(
(\<forall> (bytes::(int list)) (dest::int) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  (CharArray.full dest i (sublist (0::int) i bytes :: (int list)))) |-- (  (CharArray.full dest n bytes))))))"

abbreviation memcpy_return_wit_1_split_goal_spatial :: "bool" where
  "memcpy_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (bytes::(int list)) (dest::int) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  (CharArray.full dest i (sublist (0::int) i bytes :: (int list)))) |-- (  (CharArray.full dest n bytes)))))"

abbreviation memcpy_partial_solve_wit_1 :: "bool" where
  "memcpy_partial_solve_wit_1 \<equiv>
    (\<forall> (bytes::(int list)) (dest::int) (src::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  (CharArray.full dest i (sublist (0::int) i bytes :: (int list)))
  ** (CharArray.undef_seg dest i n)
  ** (CharArray.full src n bytes)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p
  &&  (store_char (src + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i bytes 0))
  ** (CharArray.missing_i src i (0::int) n bytes)
  ** (CharArray.full dest i (sublist (0::int) i bytes :: (int list)))
  ** (CharArray.undef_seg dest i n)))))"

abbreviation memcpy_partial_solve_wit_2 :: "bool" where
  "memcpy_partial_solve_wit_2 \<equiv>
    (\<forall> (bytes::(int list)) (dest::int) (src::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  (CharArray.full src n bytes)
  ** (CharArray.full dest i (sublist (0::int) i bytes :: (int list)))
  ** (CharArray.undef_seg dest i n)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p
  &&  (undef_store_char (dest + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg dest (i + 1) n)
  ** (CharArray.full src n bytes)
  ** (CharArray.full dest i (sublist (0::int) i bytes :: (int list)))))))"

abbreviation memmove_safety_wit_1 :: "bool" where
  "memmove_safety_wit_1 \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest < src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      ((source + n) <= (Zlength memory)) \<longrightarrow>
      ((destination + n) <= (Zlength memory)) \<longrightarrow>
      (src = (base + source)) \<longrightarrow>
      (dest = (base + destination)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full base (Zlength memory) memory)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation memmove_safety_wit_2 :: "bool" where
  "memmove_safety_wit_2 \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest < src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_full dest n)
  ** (CharArray.full src n bytes)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation memmove_safety_wit_3 :: "bool" where
  "memmove_safety_wit_3 \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      (destination < source) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      (value = (Znth (source + i) memory (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (replace_Znth (i - (-destination)) (signed_last_nbits value (8::int) :: int) (memmove_content memory source destination i :: (int list)) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest0)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n0)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''value'') # INT |-> value)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation memmove_safety_wit_4 :: "bool" where
  "memmove_safety_wit_4 \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      (destination < source) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      (value = (Znth (source + i) memory (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (replace_Znth (i - (-destination)) (signed_last_nbits value (8::int) :: int) (memmove_content memory source destination i :: (int list)) :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest0)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n0)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''value'') # INT |-> value)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation memmove_safety_wit_5 :: "bool" where
  "memmove_safety_wit_5 \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      (value = (Znth i bytes (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.full dest0 (i + 1) ((sublist (0::int) i bytes :: (int list)) @ ((signed_last_nbits value (8::int) :: int) # ([] :: int list))))
  ** (CharArray.undef_seg dest0 (i + 1) n0)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest0)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n0)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''value'') # INT |-> value)
  ** (CharArray.full src0 n0 bytes)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation memmove_safety_wit_6 :: "bool" where
  "memmove_safety_wit_6 \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      (value = (Znth i bytes (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.full dest0 (i + 1) ((sublist (0::int) i bytes :: (int list)) @ ((signed_last_nbits value (8::int) :: int) # ([] :: int list))))
  ** (CharArray.undef_seg dest0 (i + 1) n0)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest0)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n0)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''value'') # INT |-> value)
  ** (CharArray.full src0 n0 bytes)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation memmove_safety_wit_7 :: "bool" where
  "memmove_safety_wit_7 \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (source <= destination) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest0)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n0)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation memmove_safety_wit_8 :: "bool" where
  "memmove_safety_wit_8 \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest0)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n0)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg dest0 (0::int) i)
  ** (CharArray.full (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - i) (sublist i n0 bytes :: (int list)))
  ** (CharArray.full src0 n0 bytes)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation memmove_safety_wit_9 :: "bool" where
  "memmove_safety_wit_9 \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i > 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (source <= destination) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest0)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n0)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)))) |-- (  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i - 1))\<rceil>\<^sub>p))))"

abbreviation memmove_safety_wit_10 :: "bool" where
  "memmove_safety_wit_10 \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i > 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (source <= destination) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest0)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n0)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation memmove_safety_wit_11 :: "bool" where
  "memmove_safety_wit_11 \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i > 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest0)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n0)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg dest0 (0::int) i)
  ** (CharArray.full (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - i) (sublist i n0 bytes :: (int list)))
  ** (CharArray.full src0 n0 bytes)) |-- (  \<lceil>((i - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i - 1))\<rceil>\<^sub>p))))"

abbreviation memmove_safety_wit_12 :: "bool" where
  "memmove_safety_wit_12 \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i > 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest0)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n0)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** (CharArray.undef_seg dest0 (0::int) i)
  ** (CharArray.full (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - i) (sublist i n0 bytes :: (int list)))
  ** (CharArray.full src0 n0 bytes)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation memmove_entail_wit_1_1 :: "bool" where
  "memmove_entail_wit_1_1 \<equiv>
    (
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest < src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      ((source + n) <= (Zlength memory)) \<longrightarrow>
      ((destination + n) <= (Zlength memory)) \<longrightarrow>
      (src = (base + source)) \<longrightarrow>
      (dest = (base + destination)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full base (Zlength memory) memory)) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 1)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii memory)\<rceil>\<^sub>p &&
  \<lceil>(0 <= destination)\<rceil>\<^sub>p &&
  \<lceil>(destination < source)\<rceil>\<^sub>p &&
  \<lceil>((source + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>((destination + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>(src0 = (base + source))\<rceil>\<^sub>p &&
  \<lceil>(dest0 = (base + destination))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest0)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n0)
  ** (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory source destination (0::int) :: (int list)))))))) \<or>
(
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest < src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      ((source + n) <= (Zlength memory)) \<longrightarrow>
      ((destination + n) <= (Zlength memory)) \<longrightarrow>
      (src = (base + source)) \<longrightarrow>
      (dest = (base + destination)) \<longrightarrow>
      ((  (CharArray.full base (Zlength memory) memory)) |-- (  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory source destination (0::int) :: (int list))))))))"

abbreviation memmove_entail_wit_1_1_split_goal_spatial :: "bool" where
  "memmove_entail_wit_1_1_split_goal_spatial \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest < src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      ((source + n) <= (Zlength memory)) \<longrightarrow>
      ((destination + n) <= (Zlength memory)) \<longrightarrow>
      (src = (base + source)) \<longrightarrow>
      (dest = (base + destination)) \<longrightarrow>
      ((  (CharArray.full base (Zlength memory) memory)) |-- (  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory source destination (0::int) :: (int list)))))))"

abbreviation memmove_entail_wit_1_2 :: "bool" where
  "memmove_entail_wit_1_2 \<equiv>
    (
(\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest < src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_full dest n)
  ** (CharArray.full src n bytes)) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 0)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n0)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest0)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n0)
  ** (CharArray.full dest0 (0::int) (sublist (0::int) (0::int) bytes :: (int list)))
  ** (CharArray.undef_seg dest0 (0::int) n0)
  ** (CharArray.full src0 n0 bytes)))))) \<or>
(
(\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest < src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      ((  (CharArray.undef_full dest n)
  ** (CharArray.full src n bytes)) |-- (  \<lceil>((sublist (0::int) (0::int) bytes :: (int list)) = ([] :: int list))\<rceil>\<^sub>p
  &&  (CharArray.undef_seg dest0 (0::int) n0)
  ** (CharArray.full src0 n0 bytes))))))"

abbreviation memmove_entail_wit_1_2_split_goal_1 :: "bool" where
  "memmove_entail_wit_1_2_split_goal_1 \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest < src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      ((  (CharArray.undef_full dest n)
  ** (CharArray.full src n bytes)) |-- (  \<lceil>((sublist (0::int) (0::int) bytes :: (int list)) = ([] :: int list))\<rceil>\<^sub>p))))"

abbreviation memmove_entail_wit_1_2_split_goal_spatial :: "bool" where
  "memmove_entail_wit_1_2_split_goal_spatial \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest < src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      ((  (CharArray.undef_full dest n)
  ** (CharArray.full src n bytes)) |-- (  (CharArray.undef_seg dest0 (0::int) n0)
  ** (CharArray.full src0 n0 bytes)))))"

abbreviation memmove_entail_wit_2_1 :: "bool" where
  "memmove_entail_wit_2_1 \<equiv>
    (
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i < n0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      (destination < source) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory source destination i :: (int list)))) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 1)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii memory)\<rceil>\<^sub>p &&
  \<lceil>(0 <= destination)\<rceil>\<^sub>p &&
  \<lceil>(destination < source)\<rceil>\<^sub>p &&
  \<lceil>((source + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>((destination + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>(src0 = (base + source))\<rceil>\<^sub>p &&
  \<lceil>(dest0 = (base + destination))\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - (-source)) (memmove_content memory source destination i :: (int list)) 0) = (Znth (source + i) memory (0::int) :: int))\<rceil>\<^sub>p
  &&  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (memmove_content memory source destination i :: (int list)))))))) \<or>
(
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i < n0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      (destination < source) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory source destination i :: (int list)))) |-- (  \<lceil>((Znth (i - (-source)) (memmove_content memory source destination i :: (int list)) 0) = (Znth (source + i) memory (0::int) :: int))\<rceil>\<^sub>p
  &&  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (memmove_content memory source destination i :: (int list))))))))"

abbreviation memmove_entail_wit_2_1_split_goal_1 :: "bool" where
  "memmove_entail_wit_2_1_split_goal_1 \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i < n0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      (destination < source) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory source destination i :: (int list)))) |-- (  \<lceil>((Znth (i - (-source)) (memmove_content memory source destination i :: (int list)) 0) = (Znth (source + i) memory (0::int) :: int))\<rceil>\<^sub>p))))"

abbreviation memmove_entail_wit_2_1_split_goal_spatial :: "bool" where
  "memmove_entail_wit_2_1_split_goal_spatial \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i < n0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      (destination < source) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory source destination i :: (int list)))) |-- (  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (memmove_content memory source destination i :: (int list)))))))"

abbreviation memmove_entail_wit_2_2 :: "bool" where
  "memmove_entail_wit_2_2 \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i < n0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      ((  (CharArray.full src0 n0 bytes)
  ** (CharArray.full dest0 i (sublist (0::int) i bytes :: (int list)))
  ** (CharArray.undef_seg dest0 i n0)) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 0)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n0)\<rceil>\<^sub>p &&
  \<lceil>((Znth i bytes 0) = (Znth i bytes (0::int) :: int))\<rceil>\<^sub>p
  &&  (CharArray.full dest0 i (sublist (0::int) i bytes :: (int list)))
  ** (CharArray.undef_seg dest0 i n0)
  ** (CharArray.full src0 n0 bytes)))))"

abbreviation memmove_entail_wit_3_1 :: "bool" where
  "memmove_entail_wit_3_1 \<equiv>
    (
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      (destination < source) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      (value = (Znth (source + i) memory (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (replace_Znth (i - (-destination)) (signed_last_nbits value (8::int) :: int) (memmove_content memory source destination i :: (int list)) :: (int list)))) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 1)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii memory)\<rceil>\<^sub>p &&
  \<lceil>(0 <= destination)\<rceil>\<^sub>p &&
  \<lceil>(destination < source)\<rceil>\<^sub>p &&
  \<lceil>((source + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>((destination + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>(src0 = (base + source))\<rceil>\<^sub>p &&
  \<lceil>(dest0 = (base + destination))\<rceil>\<^sub>p
  &&  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory source destination (i + 1) :: (int list)))))))) \<or>
(
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      (destination < source) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      (value = (Znth (source + i) memory (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (replace_Znth (i - (-destination)) (signed_last_nbits value (8::int) :: int) (memmove_content memory source destination i :: (int list)) :: (int list)))) |-- (  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory source destination (i + 1) :: (int list))))))))"

abbreviation memmove_entail_wit_3_1_split_goal_spatial :: "bool" where
  "memmove_entail_wit_3_1_split_goal_spatial \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      (destination < source) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      (value = (Znth (source + i) memory (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (replace_Znth (i - (-destination)) (signed_last_nbits value (8::int) :: int) (memmove_content memory source destination i :: (int list)) :: (int list)))) |-- (  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory source destination (i + 1) :: (int list)))))))"

abbreviation memmove_entail_wit_3_2 :: "bool" where
  "memmove_entail_wit_3_2 \<equiv>
    (
(\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      (value = (Znth i bytes (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.full dest0 (i + 1) ((sublist (0::int) i bytes :: (int list)) @ ((signed_last_nbits value (8::int) :: int) # ([] :: int list))))
  ** (CharArray.undef_seg dest0 (i + 1) n0)
  ** (CharArray.full src0 n0 bytes)) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 0)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n0)\<rceil>\<^sub>p
  &&  (CharArray.full dest0 (i + 1) (sublist (0::int) (i + 1) bytes :: (int list)))
  ** (CharArray.undef_seg dest0 (i + 1) n0)
  ** (CharArray.full src0 n0 bytes)))))) \<or>
(
(\<forall> (bytes::(int list)) (mode::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      (value = (Znth i bytes (0::int) :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((sublist (0::int) i bytes :: (int list)) @ ((signed_last_nbits value (8::int) :: int) # ([] :: int list))) = (sublist (0::int) (i + 1) bytes :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation memmove_entail_wit_3_2_split_goal_1 :: "bool" where
  "memmove_entail_wit_3_2_split_goal_1 \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      (value = (Znth i bytes (0::int) :: int)) \<longrightarrow>
      (((sublist (0::int) i bytes :: (int list)) @ ((signed_last_nbits value (8::int) :: int) # ([] :: int list))) = (sublist (0::int) (i + 1) bytes :: (int list)))))"

abbreviation memmove_entail_wit_4_1 :: "bool" where
  "memmove_entail_wit_4_1 \<equiv>
    (
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest >= src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      ((source + n) <= (Zlength memory)) \<longrightarrow>
      ((destination + n) <= (Zlength memory)) \<longrightarrow>
      (src = (base + source)) \<longrightarrow>
      (dest = (base + destination)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full base (Zlength memory) memory)) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 1)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii memory)\<rceil>\<^sub>p &&
  \<lceil>(0 <= source)\<rceil>\<^sub>p &&
  \<lceil>(source <= destination)\<rceil>\<^sub>p &&
  \<lceil>((source + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>((destination + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>(src0 = (base + source))\<rceil>\<^sub>p &&
  \<lceil>(dest0 = (base + destination))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest0)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n0)
  ** (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + n) (destination + n) (n0 - n) :: (int list)))))))) \<or>
(
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest >= src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      ((source + n) <= (Zlength memory)) \<longrightarrow>
      ((destination + n) <= (Zlength memory)) \<longrightarrow>
      (src = (base + source)) \<longrightarrow>
      (dest = (base + destination)) \<longrightarrow>
      ((  (CharArray.full base (Zlength memory) memory)) |-- (  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + n) (destination + n) (n0 - n) :: (int list))))))))"

abbreviation memmove_entail_wit_4_1_split_goal_spatial :: "bool" where
  "memmove_entail_wit_4_1_split_goal_spatial \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest >= src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      ((source + n) <= (Zlength memory)) \<longrightarrow>
      ((destination + n) <= (Zlength memory)) \<longrightarrow>
      (src = (base + source)) \<longrightarrow>
      (dest = (base + destination)) \<longrightarrow>
      ((  (CharArray.full base (Zlength memory) memory)) |-- (  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + n) (destination + n) (n0 - n) :: (int list)))))))"

abbreviation memmove_entail_wit_4_2 :: "bool" where
  "memmove_entail_wit_4_2 \<equiv>
    (
(\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest >= src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_full dest n)
  ** (CharArray.full src n bytes)) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n <= n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 0)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n0)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest0)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src0)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n0)
  ** (CharArray.undef_seg dest0 (0::int) n)
  ** (CharArray.full (dest0 + (n * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - n) (sublist n n0 bytes :: (int list)))
  ** (CharArray.full src0 n0 bytes)))))) \<or>
(
(\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest >= src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      ((  (CharArray.undef_full dest n)
  ** (CharArray.full src n bytes)) |-- (  \<lceil>((sublist n0 n0 bytes :: (int list)) = ([] :: int list))\<rceil>\<^sub>p
  &&  (CharArray.undef_seg dest0 (0::int) n)
  ** (CharArray.full src0 n0 bytes))))))"

abbreviation memmove_entail_wit_4_2_split_goal_1 :: "bool" where
  "memmove_entail_wit_4_2_split_goal_1 \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest >= src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      ((  (CharArray.undef_full dest n)
  ** (CharArray.full src n bytes)) |-- (  \<lceil>((sublist n0 n0 bytes :: (int list)) = ([] :: int list))\<rceil>\<^sub>p))))"

abbreviation memmove_entail_wit_4_2_split_goal_spatial :: "bool" where
  "memmove_entail_wit_4_2_split_goal_spatial \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (dest::int) (src::int) (n::int).
      ((dest >= src) \<longrightarrow>
      (dest = dest0) \<longrightarrow>
      (src = src0) \<longrightarrow>
      (n = n0) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n) \<longrightarrow>
      ((  (CharArray.undef_full dest n)
  ** (CharArray.full src n bytes)) |-- (  (CharArray.undef_seg dest0 (0::int) n)
  ** (CharArray.full src0 n0 bytes)))))"

abbreviation memmove_entail_wit_5_1 :: "bool" where
  "memmove_entail_wit_5_1 \<equiv>
    (
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i > 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (source <= destination) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)))) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i - 1))\<rceil>\<^sub>p &&
  \<lceil>((i - 1) < n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 1)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii memory)\<rceil>\<^sub>p &&
  \<lceil>(0 <= source)\<rceil>\<^sub>p &&
  \<lceil>(source <= destination)\<rceil>\<^sub>p &&
  \<lceil>((source + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>((destination + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>(src0 = (base + source))\<rceil>\<^sub>p &&
  \<lceil>(dest0 = (base + destination))\<rceil>\<^sub>p &&
  \<lceil>((Znth ((i - 1) - (-source)) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)) 0) = (Znth (source + (i - 1)) memory (0::int) :: int))\<rceil>\<^sub>p
  &&  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (memmove_content memory (source + ((i - 1) + 1)) (destination + ((i - 1) + 1)) (n0 - ((i - 1) + 1)) :: (int list)))))))) \<or>
(
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i > 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (source <= destination) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)))) |-- (  \<lceil>((Znth ((i - 1) - (-source)) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)) 0) = (Znth (source + (i - 1)) memory (0::int) :: int))\<rceil>\<^sub>p
  &&  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (memmove_content memory (source + ((i - 1) + 1)) (destination + ((i - 1) + 1)) (n0 - ((i - 1) + 1)) :: (int list))))))))"

abbreviation memmove_entail_wit_5_1_split_goal_1 :: "bool" where
  "memmove_entail_wit_5_1_split_goal_1 \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i > 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (source <= destination) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)))) |-- (  \<lceil>((Znth ((i - 1) - (-source)) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)) 0) = (Znth (source + (i - 1)) memory (0::int) :: int))\<rceil>\<^sub>p))))"

abbreviation memmove_entail_wit_5_1_split_goal_spatial :: "bool" where
  "memmove_entail_wit_5_1_split_goal_spatial \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i > 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (source <= destination) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)))) |-- (  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (memmove_content memory (source + ((i - 1) + 1)) (destination + ((i - 1) + 1)) (n0 - ((i - 1) + 1)) :: (int list)))))))"

abbreviation memmove_entail_wit_5_2 :: "bool" where
  "memmove_entail_wit_5_2 \<equiv>
    (
(\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i > 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      ((  (CharArray.full src0 n0 bytes)
  ** (CharArray.undef_seg dest0 (0::int) i)
  ** (CharArray.full (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - i) (sublist i n0 bytes :: (int list)))) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i - 1))\<rceil>\<^sub>p &&
  \<lceil>((i - 1) < n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 0)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n0)\<rceil>\<^sub>p &&
  \<lceil>((Znth (i - 1) bytes 0) = (Znth (i - 1) bytes (0::int) :: int))\<rceil>\<^sub>p
  &&  (CharArray.undef_seg dest0 (0::int) ((i - 1) + 1))
  ** (CharArray.full (dest0 + (((i - 1) + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - ((i - 1) + 1)) (sublist ((i - 1) + 1) n0 bytes :: (int list)))
  ** (CharArray.full src0 n0 bytes)))))) \<or>
(
(\<forall> (bytes::(int list)) (mode::int) (dest0::int) (n0::int) (i::int).
      ((i > 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      ((  (CharArray.full (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - i) (sublist i n0 bytes :: (int list)))) |-- (  (CharArray.full (dest0 + (((i - 1) + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - ((i - 1) + 1)) (sublist ((i - 1) + 1) n0 bytes :: (int list))))))))"

abbreviation memmove_entail_wit_5_2_split_goal_spatial :: "bool" where
  "memmove_entail_wit_5_2_split_goal_spatial \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (n0::int) (i::int).
      ((i > 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      ((  (CharArray.full (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - i) (sublist i n0 bytes :: (int list)))) |-- (  (CharArray.full (dest0 + (((i - 1) + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - ((i - 1) + 1)) (sublist ((i - 1) + 1) n0 bytes :: (int list)))))))"

abbreviation memmove_entail_wit_6_1 :: "bool" where
  "memmove_entail_wit_6_1 \<equiv>
    (
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (source <= destination) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      (value = (Znth (source + i) memory (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (replace_Znth (i - (-destination)) (signed_last_nbits value (8::int) :: int) (memmove_content memory (source + (i + 1)) (destination + (i + 1)) (n0 - (i + 1)) :: (int list)) :: (int list)))) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 1)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii memory)\<rceil>\<^sub>p &&
  \<lceil>(0 <= source)\<rceil>\<^sub>p &&
  \<lceil>(source <= destination)\<rceil>\<^sub>p &&
  \<lceil>((source + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>((destination + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>(src0 = (base + source))\<rceil>\<^sub>p &&
  \<lceil>(dest0 = (base + destination))\<rceil>\<^sub>p
  &&  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)))))))) \<or>
(
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (source <= destination) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      (value = (Znth (source + i) memory (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (replace_Znth (i - (-destination)) (signed_last_nbits value (8::int) :: int) (memmove_content memory (source + (i + 1)) (destination + (i + 1)) (n0 - (i + 1)) :: (int list)) :: (int list)))) |-- (  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list))))))))"

abbreviation memmove_entail_wit_6_1_split_goal_spatial :: "bool" where
  "memmove_entail_wit_6_1_split_goal_spatial \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (source <= destination) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      (value = (Znth (source + i) memory (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (replace_Znth (i - (-destination)) (signed_last_nbits value (8::int) :: int) (memmove_content memory (source + (i + 1)) (destination + (i + 1)) (n0 - (i + 1)) :: (int list)) :: (int list)))) |-- (  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)))))))"

abbreviation memmove_entail_wit_6_2 :: "bool" where
  "memmove_entail_wit_6_2 \<equiv>
    (
(\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      (value = (Znth i bytes (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.undef_seg dest0 (0::int) i)
  ** (store_char (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (signed_last_nbits value (8::int) :: int))
  ** (CharArray.full (dest0 + ((i + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - (i + 1)) (sublist (i + 1) n0 bytes :: (int list)))
  ** (CharArray.full src0 n0 bytes)) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 0)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n0)\<rceil>\<^sub>p
  &&  (CharArray.undef_seg dest0 (0::int) i)
  ** (CharArray.full (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - i) (sublist i n0 bytes :: (int list)))
  ** (CharArray.full src0 n0 bytes)))))) \<or>
(
(\<forall> (bytes::(int list)) (mode::int) (dest0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      (value = (Znth i bytes (0::int) :: int)) \<longrightarrow>
      ((  (store_char (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (signed_last_nbits value (8::int) :: int))
  ** (CharArray.full (dest0 + ((i + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - (i + 1)) (sublist (i + 1) n0 bytes :: (int list)))) |-- (  (CharArray.full (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - i) (sublist i n0 bytes :: (int list))))))))"

abbreviation memmove_entail_wit_6_2_split_goal_spatial :: "bool" where
  "memmove_entail_wit_6_2_split_goal_spatial \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      (value = (Znth i bytes (0::int) :: int)) \<longrightarrow>
      ((  (store_char (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (signed_last_nbits value (8::int) :: int))
  ** (CharArray.full (dest0 + ((i + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - (i + 1)) (sublist (i + 1) n0 bytes :: (int list)))) |-- (  (CharArray.full (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - i) (sublist i n0 bytes :: (int list)))))))"

abbreviation memmove_return_wit_1 :: "bool" where
  "memmove_return_wit_1 \<equiv>
    (
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i >= n0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      (destination < source) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory source destination i :: (int list)))) |-- (  \<lceil>(dest0 = dest0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 1)\<rceil>\<^sub>p
  &&  (CharArray.full base (Zlength memory) (memmove_content memory source destination n0 :: (int list)))))))) \<or>
(
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i >= n0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      (destination < source) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory source destination i :: (int list)))) |-- (  (CharArray.full base (Zlength memory) (memmove_content memory source destination n0 :: (int list))))))))"

abbreviation memmove_return_wit_1_split_goal_spatial :: "bool" where
  "memmove_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i >= n0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      (destination < source) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory source destination i :: (int list)))) |-- (  (CharArray.full base (Zlength memory) (memmove_content memory source destination n0 :: (int list)))))))"

abbreviation memmove_return_wit_2 :: "bool" where
  "memmove_return_wit_2 \<equiv>
    (
(\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i >= n0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      ((  (CharArray.full dest0 i (sublist (0::int) i bytes :: (int list)))
  ** (CharArray.undef_seg dest0 i n0)
  ** (CharArray.full src0 n0 bytes)) |-- (  \<lceil>(dest0 = dest0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 0)\<rceil>\<^sub>p
  &&  (CharArray.full dest0 n0 bytes)
  ** (CharArray.full src0 n0 bytes)))))) \<or>
(
(\<forall> (bytes::(int list)) (mode::int) (dest0::int) (n0::int) (i::int).
      ((i >= n0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      ((  (CharArray.full dest0 i (sublist (0::int) i bytes :: (int list)))) |-- (  (CharArray.full dest0 n0 bytes))))))"

abbreviation memmove_return_wit_2_split_goal_spatial :: "bool" where
  "memmove_return_wit_2_split_goal_spatial \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (n0::int) (i::int).
      ((i >= n0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      ((  (CharArray.full dest0 i (sublist (0::int) i bytes :: (int list)))) |-- (  (CharArray.full dest0 n0 bytes)))))"

abbreviation memmove_return_wit_3 :: "bool" where
  "memmove_return_wit_3 \<equiv>
    (
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i <= 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (source <= destination) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)))) |-- (  \<lceil>(dest0 = dest0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 1)\<rceil>\<^sub>p
  &&  (CharArray.full base (Zlength memory) (memmove_content memory source destination n0 :: (int list)))))))) \<or>
(
(\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i <= 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (source <= destination) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)))) |-- (  (CharArray.full base (Zlength memory) (memmove_content memory source destination n0 :: (int list))))))))"

abbreviation memmove_return_wit_3_split_goal_spatial :: "bool" where
  "memmove_return_wit_3_split_goal_spatial \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i <= 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (source <= destination) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)))) |-- (  (CharArray.full base (Zlength memory) (memmove_content memory source destination n0 :: (int list)))))))"

abbreviation memmove_return_wit_4 :: "bool" where
  "memmove_return_wit_4 \<equiv>
    (
(\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i <= 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      ((  (CharArray.undef_seg dest0 (0::int) i)
  ** (CharArray.full (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - i) (sublist i n0 bytes :: (int list)))
  ** (CharArray.full src0 n0 bytes)) |-- (  \<lceil>(dest0 = dest0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 0)\<rceil>\<^sub>p
  &&  (CharArray.full dest0 n0 bytes)
  ** (CharArray.full src0 n0 bytes)))))) \<or>
(
(\<forall> (bytes::(int list)) (mode::int) (dest0::int) (n0::int) (i::int).
      ((i <= 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      ((  (CharArray.full (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - i) (sublist i n0 bytes :: (int list)))) |-- (  (CharArray.full dest0 n0 bytes))))))"

abbreviation memmove_return_wit_4_split_goal_spatial :: "bool" where
  "memmove_return_wit_4_split_goal_spatial \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (n0::int) (i::int).
      ((i <= 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      ((  (CharArray.full (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - i) (sublist i n0 bytes :: (int list)))) |-- (  (CharArray.full dest0 n0 bytes)))))"

abbreviation memmove_partial_solve_wit_1 :: "bool" where
  "memmove_partial_solve_wit_1 \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i < n0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      (destination < source) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory source destination i :: (int list)))) |-- (  \<lceil>(i < n0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 1)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii memory)\<rceil>\<^sub>p &&
  \<lceil>(0 <= destination)\<rceil>\<^sub>p &&
  \<lceil>(destination < source)\<rceil>\<^sub>p &&
  \<lceil>((source + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>((destination + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>(src0 = (base + source))\<rceil>\<^sub>p &&
  \<lceil>(dest0 = (base + destination))\<rceil>\<^sub>p
  &&  (store_char (src0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth (i - (-source)) (memmove_content memory source destination i :: (int list)) 0))
  ** (CharArray.missing_i src0 i (-source) ((Zlength memory) - source) (memmove_content memory source destination i :: (int list)))))))"

abbreviation memmove_partial_solve_wit_2 :: "bool" where
  "memmove_partial_solve_wit_2 \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i < n0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      ((  (CharArray.full dest0 i (sublist (0::int) i bytes :: (int list)))
  ** (CharArray.undef_seg dest0 i n0)
  ** (CharArray.full src0 n0 bytes)) |-- (  \<lceil>(i < n0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 0)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n0)\<rceil>\<^sub>p
  &&  (store_char (src0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth i bytes 0))
  ** (CharArray.missing_i src0 i (0::int) n0 bytes)
  ** (CharArray.full dest0 i (sublist (0::int) i bytes :: (int list)))
  ** (CharArray.undef_seg dest0 i n0)))))"

abbreviation memmove_partial_solve_wit_3 :: "bool" where
  "memmove_partial_solve_wit_3 \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= destination) \<longrightarrow>
      (destination < source) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      (value = (Znth (source + i) memory (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (memmove_content memory source destination i :: (int list)))) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 1)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii memory)\<rceil>\<^sub>p &&
  \<lceil>(0 <= destination)\<rceil>\<^sub>p &&
  \<lceil>(destination < source)\<rceil>\<^sub>p &&
  \<lceil>((source + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>((destination + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>(src0 = (base + source))\<rceil>\<^sub>p &&
  \<lceil>(dest0 = (base + destination))\<rceil>\<^sub>p &&
  \<lceil>(value = (Znth (source + i) memory (0::int) :: int))\<rceil>\<^sub>p
  &&  (undef_store_char (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.missing_i dest0 i (-destination) ((Zlength memory) - destination) (memmove_content memory source destination i :: (int list)))))))"

abbreviation memmove_partial_solve_wit_4 :: "bool" where
  "memmove_partial_solve_wit_4 \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      (value = (Znth i bytes (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.full dest0 i (sublist (0::int) i bytes :: (int list)))
  ** (CharArray.undef_seg dest0 i n0)
  ** (CharArray.full src0 n0 bytes)) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 0)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n0)\<rceil>\<^sub>p &&
  \<lceil>(value = (Znth i bytes (0::int) :: int))\<rceil>\<^sub>p
  &&  (undef_store_char (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg dest0 (i + 1) n0)
  ** (CharArray.full dest0 i (sublist (0::int) i bytes :: (int list)))
  ** (CharArray.full src0 n0 bytes)))))"

abbreviation memmove_partial_solve_wit_5 :: "bool" where
  "memmove_partial_solve_wit_5 \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i > 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (source <= destination) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      ((  (CharArray.seg src0 (-source) ((Zlength memory) - source) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)))) |-- (  \<lceil>(i > 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 1)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii memory)\<rceil>\<^sub>p &&
  \<lceil>(0 <= source)\<rceil>\<^sub>p &&
  \<lceil>(source <= destination)\<rceil>\<^sub>p &&
  \<lceil>((source + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>((destination + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>(src0 = (base + source))\<rceil>\<^sub>p &&
  \<lceil>(dest0 = (base + destination))\<rceil>\<^sub>p
  &&  (store_char (src0 + ((i - 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth ((i - 1) - (-source)) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)) 0))
  ** (CharArray.missing_i src0 (i - 1) (-source) ((Zlength memory) - source) (memmove_content memory (source + i) (destination + i) (n0 - i) :: (int list)))))))"

abbreviation memmove_partial_solve_wit_6 :: "bool" where
  "memmove_partial_solve_wit_6 \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int).
      ((i > 0) \<longrightarrow>
      (0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      ((  (CharArray.undef_seg dest0 (0::int) i)
  ** (CharArray.full (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - i) (sublist i n0 bytes :: (int list)))
  ** (CharArray.full src0 n0 bytes)) |-- (  \<lceil>(i > 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 0)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n0)\<rceil>\<^sub>p
  &&  (store_char (src0 + ((i - 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (Znth (i - 1) bytes 0))
  ** (CharArray.missing_i src0 (i - 1) (0::int) n0 bytes)
  ** (CharArray.undef_seg dest0 (0::int) i)
  ** (CharArray.full (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - i) (sublist i n0 bytes :: (int list)))))))"

abbreviation memmove_partial_solve_wit_7 :: "bool" where
  "memmove_partial_solve_wit_7 \<equiv>
    (\<forall> (memory::(int list)) (base::int) (source::int) (destination::int) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 1) \<longrightarrow>
      (all_ascii memory) \<longrightarrow>
      (0 <= source) \<longrightarrow>
      (source <= destination) \<longrightarrow>
      ((source + n0) <= (Zlength memory)) \<longrightarrow>
      ((destination + n0) <= (Zlength memory)) \<longrightarrow>
      (src0 = (base + source)) \<longrightarrow>
      (dest0 = (base + destination)) \<longrightarrow>
      (value = (Znth (source + i) memory (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.seg dest0 (-destination) ((Zlength memory) - destination) (memmove_content memory (source + (i + 1)) (destination + (i + 1)) (n0 - (i + 1)) :: (int list)))) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 1)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii memory)\<rceil>\<^sub>p &&
  \<lceil>(0 <= source)\<rceil>\<^sub>p &&
  \<lceil>(source <= destination)\<rceil>\<^sub>p &&
  \<lceil>((source + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>((destination + n0) <= (Zlength memory))\<rceil>\<^sub>p &&
  \<lceil>(src0 = (base + source))\<rceil>\<^sub>p &&
  \<lceil>(dest0 = (base + destination))\<rceil>\<^sub>p &&
  \<lceil>(value = (Znth (source + i) memory (0::int) :: int))\<rceil>\<^sub>p
  &&  (undef_store_char (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.missing_i dest0 i (-destination) ((Zlength memory) - destination) (memmove_content memory (source + (i + 1)) (destination + (i + 1)) (n0 - (i + 1)) :: (int list)))))))"

abbreviation memmove_partial_solve_wit_8 :: "bool" where
  "memmove_partial_solve_wit_8 \<equiv>
    (\<forall> (bytes::(int list)) (mode::int) (dest0::int) (src0::int) (n0::int) (i::int) (value::int).
      ((0 <= n0) \<longrightarrow>
      (n0 < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i < n0) \<longrightarrow>
      (mode = 0) \<longrightarrow>
      (all_ascii bytes) \<longrightarrow>
      ((Zlength bytes) = n0) \<longrightarrow>
      (value = (Znth i bytes (0::int) :: int)) \<longrightarrow>
      ((  (CharArray.undef_seg dest0 (0::int) (i + 1))
  ** (CharArray.full (dest0 + ((i + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - (i + 1)) (sublist (i + 1) n0 bytes :: (int list)))
  ** (CharArray.full src0 n0 bytes)) |-- (  \<lceil>(0 <= n0)\<rceil>\<^sub>p &&
  \<lceil>(n0 < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i < n0)\<rceil>\<^sub>p &&
  \<lceil>(mode = 0)\<rceil>\<^sub>p &&
  \<lceil>(all_ascii bytes)\<rceil>\<^sub>p &&
  \<lceil>((Zlength bytes) = n0)\<rceil>\<^sub>p &&
  \<lceil>(value = (Znth i bytes (0::int) :: int))\<rceil>\<^sub>p
  &&  (undef_store_char (dest0 + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_missing_i dest0 i (0::int) (i + 1))
  ** (CharArray.full (dest0 + ((i + 1) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) (n0 - (i + 1)) (sublist (i + 1) n0 bytes :: (int list)))
  ** (CharArray.full src0 n0 bytes)))))"

abbreviation memset_safety_wit_1 :: "bool" where
  "memset_safety_wit_1 \<equiv>
    (\<forall> (s::int) (c::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_full s n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation memset_safety_wit_2 :: "bool" where
  "memset_safety_wit_2 \<equiv>
    (\<forall> (s::int) (c::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  (CharArray.full s (i + 1) ((repeat_Z c i :: (int list)) @ (c # ([] :: int list))))
  ** (CharArray.undef_seg s (i + 1) n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation memset_safety_wit_3 :: "bool" where
  "memset_safety_wit_3 \<equiv>
    (\<forall> (s::int) (c::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  (CharArray.full s (i + 1) ((repeat_Z c i :: (int list)) @ (c # ([] :: int list))))
  ** (CharArray.undef_seg s (i + 1) n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''s'') # PTR |-> s)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation memset_entail_wit_1 :: "bool" where
  "memset_entail_wit_1 \<equiv>
    (
(\<forall> (s::int) (c::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((  (CharArray.undef_full s n)) |-- (  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= c)\<rceil>\<^sub>p &&
  \<lceil>(c <= 127)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p
  &&  (CharArray.full s (0::int) (repeat_Z c (0::int) :: (int list)))
  ** (CharArray.undef_seg s (0::int) n)))))) \<or>
(
(\<forall> (c::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((repeat_Z c (0::int) :: (int list)) = ([] :: int list))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation memset_entail_wit_1_split_goal_1 :: "bool" where
  "memset_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (c::int) (n::int).
      ((0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      ((repeat_Z c (0::int) :: (int list)) = ([] :: int list))))"

abbreviation memset_entail_wit_2 :: "bool" where
  "memset_entail_wit_2 \<equiv>
    (
(\<forall> (s::int) (c::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  (CharArray.full s (i + 1) ((repeat_Z c i :: (int list)) @ (c # ([] :: int list))))
  ** (CharArray.undef_seg s (i + 1) n)) |-- (  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= c)\<rceil>\<^sub>p &&
  \<lceil>(c <= 127)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p
  &&  (CharArray.full s (i + 1) (repeat_Z c (i + 1) :: (int list)))
  ** (CharArray.undef_seg s (i + 1) n)))))) \<or>
(
(\<forall> (c::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((repeat_Z c i :: (int list)) @ (c # ([] :: int list))) = (repeat_Z c (i + 1) :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation memset_entail_wit_2_split_goal_1 :: "bool" where
  "memset_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (c::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (((repeat_Z c i :: (int list)) @ (c # ([] :: int list))) = (repeat_Z c (i + 1) :: (int list)))))"

abbreviation memset_return_wit_1 :: "bool" where
  "memset_return_wit_1 \<equiv>
    (
(\<forall> (s::int) (c::int) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  (CharArray.full s i (repeat_Z c i :: (int list)))
  ** (CharArray.undef_seg s i n)) |-- (  \<lceil>(s = s)\<rceil>\<^sub>p
  &&  (CharArray.full s n (repeat_Z c n :: (int list)))))))) \<or>
(
(\<forall> (s::int) (c::int) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  (CharArray.full s i (repeat_Z c i :: (int list)))) |-- (  (CharArray.full s n (repeat_Z c n :: (int list))))))))"

abbreviation memset_return_wit_1_split_goal_spatial :: "bool" where
  "memset_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (s::int) (c::int) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  (CharArray.full s i (repeat_Z c i :: (int list)))) |-- (  (CharArray.full s n (repeat_Z c n :: (int list)))))))"

abbreviation memset_partial_solve_wit_1 :: "bool" where
  "memset_partial_solve_wit_1 \<equiv>
    (\<forall> (s::int) (c::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= c) \<longrightarrow>
      (c <= 127) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      ((  (CharArray.full s i (repeat_Z c i :: (int list)))
  ** (CharArray.undef_seg s i n)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= c)\<rceil>\<^sub>p &&
  \<lceil>(c <= 127)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p
  &&  (undef_store_char (s + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg s (i + 1) n)
  ** (CharArray.full s i (repeat_Z c i :: (int list)))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["repeat_Z", "CharArray.undef_missing_i", "memmove_content", "signed_last_nbits", "replace_Znth", "CharArray.seg", "Znth", "CharArray.missing_i", "CharArray.undef_seg", "sublist", "CharArray.undef_full", "INT_MAX", "Zlength", "all_ascii", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + memory_goal_Operations  + qcp_strategy_1: string_strategy_goal.string_Strategy_Correct 
+
  assumes proof_of_memcpy_safety_wit_1: "memcpy_safety_wit_1"
  and proof_of_memcpy_safety_wit_2: "memcpy_safety_wit_2"
  and proof_of_memcpy_safety_wit_3: "memcpy_safety_wit_3"
  and proof_of_memcpy_entail_wit_1: "memcpy_entail_wit_1"
  and proof_of_memcpy_entail_wit_2: "memcpy_entail_wit_2"
  and proof_of_memcpy_return_wit_1: "memcpy_return_wit_1"
  and proof_of_memcpy_partial_solve_wit_1: "memcpy_partial_solve_wit_1"
  and proof_of_memcpy_partial_solve_wit_2: "memcpy_partial_solve_wit_2"
  and proof_of_memmove_safety_wit_1: "memmove_safety_wit_1"
  and proof_of_memmove_safety_wit_2: "memmove_safety_wit_2"
  and proof_of_memmove_safety_wit_3: "memmove_safety_wit_3"
  and proof_of_memmove_safety_wit_4: "memmove_safety_wit_4"
  and proof_of_memmove_safety_wit_5: "memmove_safety_wit_5"
  and proof_of_memmove_safety_wit_6: "memmove_safety_wit_6"
  and proof_of_memmove_safety_wit_7: "memmove_safety_wit_7"
  and proof_of_memmove_safety_wit_8: "memmove_safety_wit_8"
  and proof_of_memmove_safety_wit_9: "memmove_safety_wit_9"
  and proof_of_memmove_safety_wit_10: "memmove_safety_wit_10"
  and proof_of_memmove_safety_wit_11: "memmove_safety_wit_11"
  and proof_of_memmove_safety_wit_12: "memmove_safety_wit_12"
  and proof_of_memmove_entail_wit_1_1: "memmove_entail_wit_1_1"
  and proof_of_memmove_entail_wit_1_2: "memmove_entail_wit_1_2"
  and proof_of_memmove_entail_wit_2_1: "memmove_entail_wit_2_1"
  and proof_of_memmove_entail_wit_2_2: "memmove_entail_wit_2_2"
  and proof_of_memmove_entail_wit_3_1: "memmove_entail_wit_3_1"
  and proof_of_memmove_entail_wit_3_2: "memmove_entail_wit_3_2"
  and proof_of_memmove_entail_wit_4_1: "memmove_entail_wit_4_1"
  and proof_of_memmove_entail_wit_4_2: "memmove_entail_wit_4_2"
  and proof_of_memmove_entail_wit_5_1: "memmove_entail_wit_5_1"
  and proof_of_memmove_entail_wit_5_2: "memmove_entail_wit_5_2"
  and proof_of_memmove_entail_wit_6_1: "memmove_entail_wit_6_1"
  and proof_of_memmove_entail_wit_6_2: "memmove_entail_wit_6_2"
  and proof_of_memmove_return_wit_1: "memmove_return_wit_1"
  and proof_of_memmove_return_wit_2: "memmove_return_wit_2"
  and proof_of_memmove_return_wit_3: "memmove_return_wit_3"
  and proof_of_memmove_return_wit_4: "memmove_return_wit_4"
  and proof_of_memmove_partial_solve_wit_1: "memmove_partial_solve_wit_1"
  and proof_of_memmove_partial_solve_wit_2: "memmove_partial_solve_wit_2"
  and proof_of_memmove_partial_solve_wit_3: "memmove_partial_solve_wit_3"
  and proof_of_memmove_partial_solve_wit_4: "memmove_partial_solve_wit_4"
  and proof_of_memmove_partial_solve_wit_5: "memmove_partial_solve_wit_5"
  and proof_of_memmove_partial_solve_wit_6: "memmove_partial_solve_wit_6"
  and proof_of_memmove_partial_solve_wit_7: "memmove_partial_solve_wit_7"
  and proof_of_memmove_partial_solve_wit_8: "memmove_partial_solve_wit_8"
  and proof_of_memset_safety_wit_1: "memset_safety_wit_1"
  and proof_of_memset_safety_wit_2: "memset_safety_wit_2"
  and proof_of_memset_safety_wit_3: "memset_safety_wit_3"
  and proof_of_memset_entail_wit_1: "memset_entail_wit_1"
  and proof_of_memset_entail_wit_2: "memset_entail_wit_2"
  and proof_of_memset_return_wit_1: "memset_return_wit_1"
  and proof_of_memset_partial_solve_wit_1: "memset_partial_solve_wit_1"

end
