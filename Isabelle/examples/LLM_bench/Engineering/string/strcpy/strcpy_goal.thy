theory strcpy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_string.Stdlib_StringLib" "Strategy_string.string_strategy_goal" "strcpy_c_program"
begin

named_theorems strcpy_goal_vc_proofs "Primary VC proofs"

locale strcpy_goal_Operations = QCP32BE_Operations  + CEnv strcpy_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> strcpy_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

abbreviation strcpy_safety_wit_1 :: "bool" where
  "strcpy_safety_wit_1 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int).
      ((valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (CharArray.undef_full dest ((string_length src_str :: int) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strcpy_safety_wit_2 :: "bool" where
  "strcpy_safety_wit_2 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int) (i::int).
      ((valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (CharArray.full dest i (sublist (0::int) i src_str :: (int list)))
  ** (CharArray.undef_seg dest i ((string_length src_str :: int) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strcpy_safety_wit_3 :: "bool" where
  "strcpy_safety_wit_3 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (i + 1) ((sublist (0::int) i src_str :: (int list)) @ ((Znth i (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.undef_seg dest (i + 1) ((string_length src_str :: int) + 1))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation strcpy_safety_wit_4 :: "bool" where
  "strcpy_safety_wit_4 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (i + 1) ((sublist (0::int) i src_str :: (int list)) @ ((Znth i (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.undef_seg dest (i + 1) ((string_length src_str :: int) + 1))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation strcpy_safety_wit_5 :: "bool" where
  "strcpy_safety_wit_5 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (CharArray.full dest i (sublist (0::int) i src_str :: (int list)))
  ** (CharArray.undef_seg dest i ((string_length src_str :: int) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strcpy_entail_wit_1 :: "bool" where
  "strcpy_entail_wit_1 \<equiv>
    (
(\<forall> (src_str::(int list)) (dest::int) (src::int).
      ((valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      ((  (CharArray.undef_full dest ((string_length src_str :: int) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>((string_length src_str :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (CharArray.full dest (0::int) (sublist (0::int) (0::int) src_str :: (int list)))
  ** (CharArray.undef_seg dest (0::int) ((string_length src_str :: int) + 1))
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (src_str::(int list)).
      ((valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 <= (string_length src_str :: int))\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) (0::int) src_str :: (int list)) = ([] :: int list))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strcpy_entail_wit_1_split_goal_1 :: "bool" where
  "strcpy_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (src_str::(int list)).
      ((valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      (0 <= (string_length src_str :: int))))"

abbreviation strcpy_entail_wit_1_split_goal_2 :: "bool" where
  "strcpy_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (src_str::(int list)).
      ((valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      ((sublist (0::int) (0::int) src_str :: (int list)) = ([] :: int list))))"

abbreviation strcpy_entail_wit_2 :: "bool" where
  "strcpy_entail_wit_2 \<equiv>
    (
(\<forall> (src_str::(int list)) (dest::int) (src::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (i + 1) ((sublist (0::int) i src_str :: (int list)) @ ((Znth i (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.undef_seg dest (i + 1) ((string_length src_str :: int) + 1))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))) |-- (  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>((string_length src_str :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (CharArray.full dest (i + 1) (sublist (0::int) (i + 1) src_str :: (int list)))
  ** (CharArray.undef_seg dest (i + 1) ((string_length src_str :: int) + 1))
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (src_str::(int list)) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((i + 1) <= (string_length src_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(((sublist (0::int) i src_str :: (int list)) @ ((Znth i (c_string src_str :: (int list)) 0) # ([] :: int list))) = (sublist (0::int) (i + 1) src_str :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strcpy_entail_wit_2_split_goal_1 :: "bool" where
  "strcpy_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (src_str::(int list)) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((i + 1) <= (string_length src_str :: int))))"

abbreviation strcpy_entail_wit_2_split_goal_2 :: "bool" where
  "strcpy_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (src_str::(int list)) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      (((sublist (0::int) i src_str :: (int list)) @ ((Znth i (c_string src_str :: (int list)) 0) # ([] :: int list))) = (sublist (0::int) (i + 1) src_str :: (int list)))))"

abbreviation strcpy_return_wit_1 :: "bool" where
  "strcpy_return_wit_1 \<equiv>
    (
(\<forall> (src_str::(int list)) (dest::int) (src::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (i + 1) ((sublist (0::int) i src_str :: (int list)) @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg dest (i + 1) ((string_length src_str :: int) + 1))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))) |-- (  \<lceil>(dest = dest)\<rceil>\<^sub>p
  &&  (store_string dest src_str)
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (src_str::(int list)) (dest::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (i + 1) ((sublist (0::int) i src_str :: (int list)) @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg dest (i + 1) ((string_length src_str :: int) + 1))) |-- (  (CharArray.full dest ((string_length src_str :: int) + 1) (c_string src_str :: (int list))))))))"

abbreviation strcpy_return_wit_1_split_goal_spatial :: "bool" where
  "strcpy_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (i + 1) ((sublist (0::int) i src_str :: (int list)) @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg dest (i + 1) ((string_length src_str :: int) + 1))) |-- (  (CharArray.full dest ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))))))"

abbreviation strcpy_partial_solve_wit_1 :: "bool" where
  "strcpy_partial_solve_wit_1 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest i (sublist (0::int) i src_str :: (int list)))
  ** (CharArray.undef_seg dest i ((string_length src_str :: int) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>((Znth i (c_string src_str :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>((string_length src_str :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (undef_store_char (dest + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg dest (i + 1) ((string_length src_str :: int) + 1))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** (CharArray.full dest i (sublist (0::int) i src_str :: (int list)))))))"

abbreviation strcpy_partial_solve_wit_2 :: "bool" where
  "strcpy_partial_solve_wit_2 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((string_length src_str :: int) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest i (sublist (0::int) i src_str :: (int list)))
  ** (CharArray.undef_seg dest i ((string_length src_str :: int) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>((Znth i (c_string src_str :: (int list)) 0) = 0)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>((string_length src_str :: int) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (undef_store_char (dest + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg dest (i + 1) ((string_length src_str :: int) + 1))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** (CharArray.full dest i (sublist (0::int) i src_str :: (int list)))))))"

abbreviation strncpy_safety_wit_1 :: "bool" where
  "strncpy_safety_wit_1 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int) (n::int).
      ((valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_full dest n)
  ** (store_string src src_str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strncpy_safety_wit_2 :: "bool" where
  "strncpy_safety_wit_2 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int).
      ((i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full dest i (sublist (0::int) i src_str :: (int list)))
  ** (CharArray.undef_seg dest i n)
  ** (store_string src src_str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strncpy_safety_wit_3 :: "bool" where
  "strncpy_safety_wit_3 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (i + 1) ((sublist (0::int) i src_str :: (int list)) @ ((Znth i (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.undef_seg dest (i + 1) n)
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation strncpy_safety_wit_4 :: "bool" where
  "strncpy_safety_wit_4 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (i + 1) ((sublist (0::int) i src_str :: (int list)) @ ((Znth i (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.undef_seg dest (i + 1) n)
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation strncpy_safety_wit_5 :: "bool" where
  "strncpy_safety_wit_5 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int) (n::int) (out::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (strncpy_content src_str i out) \<longrightarrow>
      ((i < n) \<longrightarrow> ((string_length src_str :: int) <= i)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full dest i out)
  ** (CharArray.undef_seg dest i n)
  ** (store_string src src_str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strncpy_safety_wit_6 :: "bool" where
  "strncpy_safety_wit_6 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int) (n::int) (out::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (strncpy_content src_str i out) \<longrightarrow>
      ((i < n) \<longrightarrow> ((string_length src_str :: int) <= i)) \<longrightarrow>
      ((  (CharArray.full dest (i + 1) (out @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg dest (i + 1) n)
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation strncpy_safety_wit_7 :: "bool" where
  "strncpy_safety_wit_7 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int) (n::int) (out::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (strncpy_content src_str i out) \<longrightarrow>
      ((i < n) \<longrightarrow> ((string_length src_str :: int) <= i)) \<longrightarrow>
      ((  (CharArray.full dest (i + 1) (out @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg dest (i + 1) n)
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation strncpy_entail_wit_1 :: "bool" where
  "strncpy_entail_wit_1 \<equiv>
    (
(\<forall> (src_str::(int list)) (dest::int) (src::int) (n::int).
      ((valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  (CharArray.undef_full dest n)
  ** (store_string src src_str)) |-- (  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (CharArray.full dest (0::int) (sublist (0::int) (0::int) src_str :: (int list)))
  ** (CharArray.undef_seg dest (0::int) n)
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (src_str::(int list)) (n::int).
      ((valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 <= (string_length src_str :: int))\<rceil>\<^sub>p &&
  \<lceil>((sublist (0::int) (0::int) src_str :: (int list)) = ([] :: int list))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncpy_entail_wit_1_split_goal_1 :: "bool" where
  "strncpy_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (src_str::(int list)) (n::int).
      ((valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= (string_length src_str :: int))))"

abbreviation strncpy_entail_wit_1_split_goal_2 :: "bool" where
  "strncpy_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (src_str::(int list)) (n::int).
      ((valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((sublist (0::int) (0::int) src_str :: (int list)) = ([] :: int list))))"

abbreviation strncpy_entail_wit_2 :: "bool" where
  "strncpy_entail_wit_2 \<equiv>
    (
(\<forall> (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (i + 1) ((sublist (0::int) i src_str :: (int list)) @ ((Znth i (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.undef_seg dest (i + 1) n)
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))) |-- (  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (CharArray.full dest (i + 1) (sublist (0::int) (i + 1) src_str :: (int list)))
  ** (CharArray.undef_seg dest (i + 1) n)
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (src_str::(int list)) (n::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((i + 1) <= (string_length src_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(((sublist (0::int) i src_str :: (int list)) @ ((Znth i (c_string src_str :: (int list)) 0) # ([] :: int list))) = (sublist (0::int) (i + 1) src_str :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncpy_entail_wit_2_split_goal_1 :: "bool" where
  "strncpy_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (src_str::(int list)) (n::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((i + 1) <= (string_length src_str :: int))))"

abbreviation strncpy_entail_wit_2_split_goal_2 :: "bool" where
  "strncpy_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (src_str::(int list)) (n::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      (((sublist (0::int) i src_str :: (int list)) @ ((Znth i (c_string src_str :: (int list)) 0) # ([] :: int list))) = (sublist (0::int) (i + 1) src_str :: (int list)))))"

abbreviation strncpy_entail_wit_3_1 :: "bool" where
  "strncpy_entail_wit_3_1 \<equiv>
    (
(\<forall> (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest i (sublist (0::int) i src_str :: (int list)))
  ** (CharArray.undef_seg dest i n)
  ** (store_string src src_str)) |-- (  EX out::(int list).
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(strncpy_content src_str i out)\<rceil>\<^sub>p &&
  \<lceil>((i < n) \<longrightarrow> ((string_length src_str :: int) <= i))\<rceil>\<^sub>p
  &&  (CharArray.full dest i out)
  ** (CharArray.undef_seg dest i n)
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (src_str::(int list)) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(strncpy_content src_str i (sublist (0::int) i src_str :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncpy_entail_wit_3_1_split_goal_1 :: "bool" where
  "strncpy_entail_wit_3_1_split_goal_1 \<equiv>
    (\<forall> (src_str::(int list)) (n::int) (i::int).
      ((i >= n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      (strncpy_content src_str i (sublist (0::int) i src_str :: (int list)))))"

abbreviation strncpy_entail_wit_3_2 :: "bool" where
  "strncpy_entail_wit_3_2 \<equiv>
    (
(\<forall> (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest i (sublist (0::int) i src_str :: (int list)))
  ** (CharArray.undef_seg dest i n)
  ** (store_string src src_str)) |-- (  EX out::(int list).
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(strncpy_content src_str i out)\<rceil>\<^sub>p &&
  \<lceil>((i < n) \<longrightarrow> ((string_length src_str :: int) <= i))\<rceil>\<^sub>p
  &&  (CharArray.full dest i out)
  ** (CharArray.undef_seg dest i n)
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (src_str::(int list)) (n::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((i < n) \<longrightarrow> ((string_length src_str :: int) <= i))\<rceil>\<^sub>p &&
  \<lceil>(strncpy_content src_str i (sublist (0::int) i src_str :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncpy_entail_wit_3_2_split_goal_1 :: "bool" where
  "strncpy_entail_wit_3_2_split_goal_1 \<equiv>
    (\<forall> (src_str::(int list)) (n::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((i < n) \<longrightarrow> ((string_length src_str :: int) <= i))))"

abbreviation strncpy_entail_wit_3_2_split_goal_2 :: "bool" where
  "strncpy_entail_wit_3_2_split_goal_2 \<equiv>
    (\<forall> (src_str::(int list)) (n::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) = 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      (strncpy_content src_str i (sublist (0::int) i src_str :: (int list)))))"

abbreviation strncpy_entail_wit_4 :: "bool" where
  "strncpy_entail_wit_4 \<equiv>
    (
(\<forall> (src_str::(int list)) (dest::int) (src::int) (n::int) (out::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (strncpy_content src_str i out) \<longrightarrow>
      ((i < n) \<longrightarrow> ((string_length src_str :: int) <= i)) \<longrightarrow>
      ((  (CharArray.full dest (i + 1) (out @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg dest (i + 1) n)
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))) |-- (  EX out_2::(int list).
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(strncpy_content src_str (i + 1) out_2)\<rceil>\<^sub>p &&
  \<lceil>(((i + 1) < n) \<longrightarrow> ((string_length src_str :: int) <= (i + 1)))\<rceil>\<^sub>p
  &&  (CharArray.full dest (i + 1) out_2)
  ** (CharArray.undef_seg dest (i + 1) n)
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (src_str::(int list)) (n::int) (out::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (strncpy_content src_str i out) \<longrightarrow>
      ((i < n) \<longrightarrow> ((string_length src_str :: int) <= i)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(strncpy_content src_str (i + 1) (out @ ((0::int) # ([] :: int list))))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncpy_entail_wit_4_split_goal_1 :: "bool" where
  "strncpy_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (src_str::(int list)) (n::int) (out::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (strncpy_content src_str i out) \<longrightarrow>
      ((i < n) \<longrightarrow> ((string_length src_str :: int) <= i)) \<longrightarrow>
      (strncpy_content src_str (i + 1) (out @ ((0::int) # ([] :: int list))))))"

abbreviation strncpy_return_wit_1 :: "bool" where
  "strncpy_return_wit_1 \<equiv>
    (
(\<forall> (src_str::(int list)) (dest::int) (src::int) (n::int) (out::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (strncpy_content src_str i out) \<longrightarrow>
      ((i < n) \<longrightarrow> ((string_length src_str :: int) <= i)) \<longrightarrow>
      ((  (CharArray.full dest i out)
  ** (CharArray.undef_seg dest i n)
  ** (store_string src src_str)) |-- (  EX out_2::(int list).
  \<lceil>(strncpy_content src_str n out_2)\<rceil>\<^sub>p &&
  \<lceil>(dest = dest)\<rceil>\<^sub>p
  &&  (CharArray.full dest n out_2)
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (src_str::(int list)) (dest::int) (n::int) (out::(int list)) (i::int).
      ((i >= n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (strncpy_content src_str i out) \<longrightarrow>
      ((i < n) \<longrightarrow> ((string_length src_str :: int) <= i)) \<longrightarrow>
      ((  (CharArray.full dest i out)) |-- (  EX out_2::(int list).
  \<lceil>(strncpy_content src_str n out_2)\<rceil>\<^sub>p
  &&  (CharArray.full dest n out_2))))))"

abbreviation strncpy_partial_solve_wit_1 :: "bool" where
  "strncpy_partial_solve_wit_1 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int).
      (((Znth i (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (i <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest i (sublist (0::int) i src_str :: (int list)))
  ** (CharArray.undef_seg dest i n)
  ** (store_string src src_str)) |-- (  \<lceil>((Znth i (c_string src_str :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(i <= (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (undef_store_char (dest + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg dest (i + 1) n)
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** (CharArray.full dest i (sublist (0::int) i src_str :: (int list)))))))"

abbreviation strncpy_partial_solve_wit_2 :: "bool" where
  "strncpy_partial_solve_wit_2 \<equiv>
    (\<forall> (src_str::(int list)) (dest::int) (src::int) (n::int) (out::(int list)) (i::int).
      ((i < n) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (strncpy_content src_str i out) \<longrightarrow>
      ((i < n) \<longrightarrow> ((string_length src_str :: int) <= i)) \<longrightarrow>
      ((  (CharArray.full dest i out)
  ** (CharArray.undef_seg dest i n)
  ** (store_string src src_str)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(strncpy_content src_str i out)\<rceil>\<^sub>p &&
  \<lceil>((i < n) \<longrightarrow> ((string_length src_str :: int) <= i))\<rceil>\<^sub>p
  &&  (undef_store_char (dest + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg dest (i + 1) n)
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** (CharArray.full dest i out)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["strncpy_content", "CharArray.undef_seg", "sublist", "CharArray.undef_full", "INT_MAX", "Stdlib_StringLib.valid_string", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + strcpy_goal_Operations  + qcp_strategy_1: string_strategy_goal.string_Strategy_Correct 
+
  assumes proof_of_strcpy_safety_wit_1: "strcpy_safety_wit_1"
  and proof_of_strcpy_safety_wit_2: "strcpy_safety_wit_2"
  and proof_of_strcpy_safety_wit_3: "strcpy_safety_wit_3"
  and proof_of_strcpy_safety_wit_4: "strcpy_safety_wit_4"
  and proof_of_strcpy_safety_wit_5: "strcpy_safety_wit_5"
  and proof_of_strcpy_entail_wit_1: "strcpy_entail_wit_1"
  and proof_of_strcpy_entail_wit_2: "strcpy_entail_wit_2"
  and proof_of_strcpy_return_wit_1: "strcpy_return_wit_1"
  and proof_of_strcpy_partial_solve_wit_1: "strcpy_partial_solve_wit_1"
  and proof_of_strcpy_partial_solve_wit_2: "strcpy_partial_solve_wit_2"
  and proof_of_strncpy_safety_wit_1: "strncpy_safety_wit_1"
  and proof_of_strncpy_safety_wit_2: "strncpy_safety_wit_2"
  and proof_of_strncpy_safety_wit_3: "strncpy_safety_wit_3"
  and proof_of_strncpy_safety_wit_4: "strncpy_safety_wit_4"
  and proof_of_strncpy_safety_wit_5: "strncpy_safety_wit_5"
  and proof_of_strncpy_safety_wit_6: "strncpy_safety_wit_6"
  and proof_of_strncpy_safety_wit_7: "strncpy_safety_wit_7"
  and proof_of_strncpy_entail_wit_1: "strncpy_entail_wit_1"
  and proof_of_strncpy_entail_wit_2: "strncpy_entail_wit_2"
  and proof_of_strncpy_entail_wit_3_1: "strncpy_entail_wit_3_1"
  and proof_of_strncpy_entail_wit_3_2: "strncpy_entail_wit_3_2"
  and proof_of_strncpy_entail_wit_4: "strncpy_entail_wit_4"
  and proof_of_strncpy_return_wit_1: "strncpy_return_wit_1"
  and proof_of_strncpy_partial_solve_wit_1: "strncpy_partial_solve_wit_1"
  and proof_of_strncpy_partial_solve_wit_2: "strncpy_partial_solve_wit_2"

end
