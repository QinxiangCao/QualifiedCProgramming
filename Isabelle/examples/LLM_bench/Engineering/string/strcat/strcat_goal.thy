theory strcat_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_string.Stdlib_StringLib" "Strategy_string.string_strategy_goal" "strcat_c_program"
begin

named_theorems strcat_goal_vc_proofs "Primary VC proofs"

locale strcat_goal_Operations = QCP32BE_Operations  + CEnv strcat_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> strcat_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("store_string", "(Stdlib_StringLib.store_string CharArray.full)"), ("valid_string", "Stdlib_StringLib.valid_string")]\<close>

abbreviation strcat_safety_wit_1 :: "bool" where
  "strcat_safety_wit_1 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strcat_safety_wit_2 :: "bool" where
  "strcat_safety_wit_2 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strcat_safety_wit_3 :: "bool" where
  "strcat_safety_wit_3 \<equiv>
    (
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k_id671::int. (((0 <= k_id671) & (k_id671 < i)) \<longrightarrow> ((Znth k_id671 dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p)))))"

abbreviation strcat_safety_wit_3_split_goal_1 :: "bool" where
  "strcat_safety_wit_3_split_goal_1 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation strcat_safety_wit_3_split_goal_2 :: "bool" where
  "strcat_safety_wit_3_split_goal_2 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation strcat_safety_wit_4 :: "bool" where
  "strcat_safety_wit_4 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation strcat_safety_wit_5 :: "bool" where
  "strcat_safety_wit_5 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strcat_safety_wit_6 :: "bool" where
  "strcat_safety_wit_6 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int) (j::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strcat_safety_wit_7 :: "bool" where
  "strcat_safety_wit_7 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int) (j::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < (string_length src_str :: int)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>((i + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + j))\<rceil>\<^sub>p))))"

abbreviation strcat_safety_wit_8 :: "bool" where
  "strcat_safety_wit_8 \<equiv>
    (
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int) (j::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (((string_length dst_str :: int) + j) + 1) ((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int) (j::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (((string_length dst_str :: int) + j) + 1) ((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p)))))"

abbreviation strcat_safety_wit_8_split_goal_1 :: "bool" where
  "strcat_safety_wit_8_split_goal_1 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int) (j::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (((string_length dst_str :: int) + j) + 1) ((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation strcat_safety_wit_8_split_goal_2 :: "bool" where
  "strcat_safety_wit_8_split_goal_2 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int) (j::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (((string_length dst_str :: int) + j) + 1) ((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))) |-- (  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation strcat_safety_wit_9 :: "bool" where
  "strcat_safety_wit_9 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int) (j::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (((string_length dst_str :: int) + j) + 1) ((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation strcat_safety_wit_10 :: "bool" where
  "strcat_safety_wit_10 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int) (j::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (((string_length dst_str :: int) + j) + 1) ((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> (j + 1))
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))) |-- (  \<lceil>((i + (j + 1)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + (j + 1)))\<rceil>\<^sub>p))))"

abbreviation strcat_safety_wit_11 :: "bool" where
  "strcat_safety_wit_11 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int) (j::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (((string_length dst_str :: int) + j) + 1) ((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> (j + 1))
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strcat_entail_wit_1 :: "bool" where
  "strcat_entail_wit_1 \<equiv>
    (
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      ((  (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(valid_string dst_str)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length dst_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p
  &&  (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (dst_str::(int list)) (src_str::(int list)).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id677::int. (((0 <= k_id677) & (k_id677 < 0)) \<longrightarrow> ((Znth k_id677 dst_str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length dst_str :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strcat_entail_wit_1_split_goal_1 :: "bool" where
  "strcat_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0)))))"

abbreviation strcat_entail_wit_1_split_goal_2 :: "bool" where
  "strcat_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= (string_length dst_str :: int))))"

abbreviation strcat_entail_wit_2 :: "bool" where
  "strcat_entail_wit_2 \<equiv>
    (
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(valid_string dst_str)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length dst_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id680::int. (((0 <= k_id680) & (k_id680 < (i + 1))) \<longrightarrow> ((Znth k_id680 dst_str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p
  &&  (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (dst_str::(int list)) (src_str::(int list)) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k_id681::int. (((0 <= k_id681) & (k_id681 < i)) \<longrightarrow> ((Znth k_id681 dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id682::int. (((0 <= k_id682) & (k_id682 < (i + 1))) \<longrightarrow> ((Znth k_id682 dst_str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length dst_str :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strcat_entail_wit_2_split_goal_1 :: "bool" where
  "strcat_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      (\<forall> k_id684::int. (((0 <= k_id684) & (k_id684 < (i + 1))) \<longrightarrow> ((Znth k_id684 dst_str (0::int) :: int) ~= 0)))))"

abbreviation strcat_entail_wit_2_split_goal_2 :: "bool" where
  "strcat_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((i + 1) <= (string_length dst_str :: int))))"

abbreviation strcat_entail_wit_3 :: "bool" where
  "strcat_entail_wit_3 \<equiv>
    (
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(valid_string dst_str)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i = (string_length dst_str :: int))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (CharArray.full dest ((string_length dst_str :: int) + 0) (dst_str @ (sublist (0::int) (0::int) src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + 0) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + 0) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k_id687::int. (((0 <= k_id687) & (k_id687 < i)) \<longrightarrow> ((Znth k_id687 dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (CharArray.missing_i dest ((string_length dst_str :: int) + 0) (0::int) ((string_length dst_str :: int) + 1) (c_string dst_str :: (int list)))) |-- (  \<lceil>(0 <= (string_length src_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(i = (string_length dst_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 = (Znth ((string_length dst_str :: int) + 0) (c_string dst_str :: (int list)) 0))\<rceil>\<^sub>p
  &&  (CharArray.full dest ((string_length dst_str :: int) + 0) (dst_str @ (sublist (0::int) (0::int) src_str :: (int list)))))))))"

abbreviation strcat_entail_wit_3_split_goal_1 :: "bool" where
  "strcat_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (CharArray.missing_i dest ((string_length dst_str :: int) + 0) (0::int) ((string_length dst_str :: int) + 1) (c_string dst_str :: (int list)))) |-- (  \<lceil>(0 <= (string_length src_str :: int))\<rceil>\<^sub>p))))"

abbreviation strcat_entail_wit_3_split_goal_2 :: "bool" where
  "strcat_entail_wit_3_split_goal_2 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (CharArray.missing_i dest ((string_length dst_str :: int) + 0) (0::int) ((string_length dst_str :: int) + 1) (c_string dst_str :: (int list)))) |-- (  \<lceil>(i = (string_length dst_str :: int))\<rceil>\<^sub>p))))"

abbreviation strcat_entail_wit_3_split_goal_3 :: "bool" where
  "strcat_entail_wit_3_split_goal_3 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (CharArray.missing_i dest ((string_length dst_str :: int) + 0) (0::int) ((string_length dst_str :: int) + 1) (c_string dst_str :: (int list)))) |-- (  \<lceil>(0 = (Znth ((string_length dst_str :: int) + 0) (c_string dst_str :: (int list)) 0))\<rceil>\<^sub>p))))"

abbreviation strcat_entail_wit_3_split_goal_spatial :: "bool" where
  "strcat_entail_wit_3_split_goal_spatial \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (CharArray.missing_i dest ((string_length dst_str :: int) + 0) (0::int) ((string_length dst_str :: int) + 1) (c_string dst_str :: (int list)))) |-- (  (CharArray.full dest ((string_length dst_str :: int) + 0) (dst_str @ (sublist (0::int) (0::int) src_str :: (int list))))))))"

abbreviation strcat_entail_wit_4 :: "bool" where
  "strcat_entail_wit_4 \<equiv>
    (
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(valid_string dst_str)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i = (string_length dst_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j < (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (dst_str::(int list)) (src_str::(int list)) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(j < (string_length src_str :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strcat_entail_wit_4_split_goal_1 :: "bool" where
  "strcat_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      (j < (string_length src_str :: int))))"

abbreviation strcat_entail_wit_5 :: "bool" where
  "strcat_entail_wit_5 \<equiv>
    (
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int) (j::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((((string_length dst_str :: int) + j) + 1) + 1) (((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))) @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg dest ((((string_length dst_str :: int) + j) + 1) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))) |-- (  \<lceil>(valid_string dst_str)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i = (string_length dst_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (CharArray.full dest ((string_length dst_str :: int) + (j + 1)) (dst_str @ (sublist (0::int) (j + 1) src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + (j + 1)) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + (j + 1)) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (i::int) (j::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((((string_length dst_str :: int) + j) + 1) + 1) (((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))) @ ((0::int) # ([] :: int list))))) |-- (  (CharArray.full dest ((string_length dst_str :: int) + (j + 1)) (dst_str @ (sublist (0::int) (j + 1) src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + (j + 1)) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0))))))"

abbreviation strcat_entail_wit_5_split_goal_spatial :: "bool" where
  "strcat_entail_wit_5_split_goal_spatial \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (i::int) (j::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((((string_length dst_str :: int) + j) + 1) + 1) (((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))) @ ((0::int) # ([] :: int list))))) |-- (  (CharArray.full dest ((string_length dst_str :: int) + (j + 1)) (dst_str @ (sublist (0::int) (j + 1) src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + (j + 1)) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)))))"

abbreviation strcat_return_wit_1 :: "bool" where
  "strcat_return_wit_1 \<equiv>
    (
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(dest = dest)\<rceil>\<^sub>p
  &&  (store_string dest (dst_str @ src_str))
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))) |-- (  (CharArray.full dest ((string_length (dst_str @ src_str) :: int) + 1) (c_string (dst_str @ src_str) :: (int list))))))))"

abbreviation strcat_return_wit_1_split_goal_spatial :: "bool" where
  "strcat_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))) |-- (  (CharArray.full dest ((string_length (dst_str @ src_str) :: int) + 1) (c_string (dst_str @ src_str) :: (int list)))))))"

abbreviation strcat_partial_solve_wit_1 :: "bool" where
  "strcat_partial_solve_wit_1 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int) (j::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(valid_string dst_str)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i = (string_length dst_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j < (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (undef_store_char (dest + ((i + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))))))"

abbreviation strcat_partial_solve_wit_2 :: "bool" where
  "strcat_partial_solve_wit_2 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (i::int) (j::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      ((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j < (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (((string_length dst_str :: int) + j) + 1) ((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))) |-- (  \<lceil>(valid_string dst_str)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>((((string_length dst_str :: int) + (string_length src_str :: int)) + 1) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i = (string_length dst_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j < (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (undef_store_char (dest + ((i + (j + 1)) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_missing_i dest (i + (j + 1)) (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + (string_length src_str :: int)) + 1))
  ** (CharArray.full dest (((string_length dst_str :: int) + j) + 1) ((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))))))"

abbreviation strncat_safety_wit_1 :: "bool" where
  "strncat_safety_wit_1 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strncat_safety_wit_2 :: "bool" where
  "strncat_safety_wit_2 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strncat_safety_wit_3 :: "bool" where
  "strncat_safety_wit_3 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation strncat_safety_wit_4 :: "bool" where
  "strncat_safety_wit_4 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation strncat_safety_wit_5 :: "bool" where
  "strncat_safety_wit_5 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''j'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strncat_safety_wit_6 :: "bool" where
  "strncat_safety_wit_6 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int) (j::int).
      ((j < n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strncat_safety_wit_7 :: "bool" where
  "strncat_safety_wit_7 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (j < n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>((i + j) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + j))\<rceil>\<^sub>p))))"

abbreviation strncat_safety_wit_8 :: "bool" where
  "strncat_safety_wit_8 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (j < n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (((string_length dst_str :: int) + j) + 1) ((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + n) + 1))) |-- (  \<lceil>((j + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (j + 1))\<rceil>\<^sub>p))))"

abbreviation strncat_safety_wit_9 :: "bool" where
  "strncat_safety_wit_9 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (j < n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (((string_length dst_str :: int) + j) + 1) ((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> j)
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + n) + 1))) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation strncat_safety_wit_10 :: "bool" where
  "strncat_safety_wit_10 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (j < n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (((string_length dst_str :: int) + j) + 1) ((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> (j + 1))
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + n) + 1))) |-- (  \<lceil>((i + (j + 1)) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + (j + 1)))\<rceil>\<^sub>p))))"

abbreviation strncat_safety_wit_11 :: "bool" where
  "strncat_safety_wit_11 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (j < n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (((string_length dst_str :: int) + j) + 1) ((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''j'') # INT |-> (j + 1))
  ** ((cenv_variable_address qcp_selected_env ''dest'') # PTR |-> dest)
  ** ((cenv_variable_address qcp_selected_env ''src'') # PTR |-> src)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + n) + 1))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation strncat_entail_wit_1 :: "bool" where
  "strncat_entail_wit_1 \<equiv>
    (
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      ((  (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(valid_string dst_str)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((((string_length dst_str :: int) + n) + 1) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length dst_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p
  &&  (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (dst_str::(int list)) (src_str::(int list)) (n::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id697::int. (((0 <= k_id697) & (k_id697 < 0)) \<longrightarrow> ((Znth k_id697 dst_str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length dst_str :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncat_entail_wit_1_split_goal_1 :: "bool" where
  "strncat_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (n::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < 0)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0)))))"

abbreviation strncat_entail_wit_1_split_goal_2 :: "bool" where
  "strncat_entail_wit_1_split_goal_2 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (n::int).
      ((valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (0 <= (string_length dst_str :: int))))"

abbreviation strncat_entail_wit_2 :: "bool" where
  "strncat_entail_wit_2 \<equiv>
    (
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(valid_string dst_str)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((((string_length dst_str :: int) + n) + 1) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length dst_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(\<forall> k_id700::int. (((0 <= k_id700) & (k_id700 < (i + 1))) \<longrightarrow> ((Znth k_id700 dst_str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p
  &&  (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (dst_str::(int list)) (src_str::(int list)) (n::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k_id701::int. (((0 <= k_id701) & (k_id701 < i)) \<longrightarrow> ((Znth k_id701 dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(\<forall> k_id702::int. (((0 <= k_id702) & (k_id702 < (i + 1))) \<longrightarrow> ((Znth k_id702 dst_str (0::int) :: int) ~= 0)))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= (string_length dst_str :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation strncat_entail_wit_2_split_goal_1 :: "bool" where
  "strncat_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (n::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      (\<forall> k_id704::int. (((0 <= k_id704) & (k_id704 < (i + 1))) \<longrightarrow> ((Znth k_id704 dst_str (0::int) :: int) ~= 0)))))"

abbreviation strncat_entail_wit_2_split_goal_2 :: "bool" where
  "strncat_entail_wit_2_split_goal_2 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (n::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((i + 1) <= (string_length dst_str :: int))))"

abbreviation strncat_entail_wit_3 :: "bool" where
  "strncat_entail_wit_3 \<equiv>
    (
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (store_string dest dst_str)
  ** (CharArray.undef_seg dest ((string_length dst_str :: int) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>(valid_string dst_str)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((((string_length dst_str :: int) + n) + 1) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i = (string_length dst_str :: int))\<rceil>\<^sub>p &&
  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (CharArray.full dest ((string_length dst_str :: int) + 0) (dst_str @ (sublist (0::int) (0::int) src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + 0) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + 0) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (n::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k_id707::int. (((0 <= k_id707) & (k_id707 < i)) \<longrightarrow> ((Znth k_id707 dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (CharArray.missing_i dest ((string_length dst_str :: int) + 0) (0::int) ((string_length dst_str :: int) + 1) (c_string dst_str :: (int list)))) |-- (  \<lceil>(0 <= (string_length src_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(i = (string_length dst_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 = (Znth ((string_length dst_str :: int) + 0) (c_string dst_str :: (int list)) 0))\<rceil>\<^sub>p
  &&  (CharArray.full dest ((string_length dst_str :: int) + 0) (dst_str @ (sublist (0::int) (0::int) src_str :: (int list)))))))))"

abbreviation strncat_entail_wit_3_split_goal_1 :: "bool" where
  "strncat_entail_wit_3_split_goal_1 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (n::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (CharArray.missing_i dest ((string_length dst_str :: int) + 0) (0::int) ((string_length dst_str :: int) + 1) (c_string dst_str :: (int list)))) |-- (  \<lceil>(0 <= (string_length src_str :: int))\<rceil>\<^sub>p))))"

abbreviation strncat_entail_wit_3_split_goal_2 :: "bool" where
  "strncat_entail_wit_3_split_goal_2 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (n::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (CharArray.missing_i dest ((string_length dst_str :: int) + 0) (0::int) ((string_length dst_str :: int) + 1) (c_string dst_str :: (int list)))) |-- (  \<lceil>(i = (string_length dst_str :: int))\<rceil>\<^sub>p))))"

abbreviation strncat_entail_wit_3_split_goal_3 :: "bool" where
  "strncat_entail_wit_3_split_goal_3 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (n::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (CharArray.missing_i dest ((string_length dst_str :: int) + 0) (0::int) ((string_length dst_str :: int) + 1) (c_string dst_str :: (int list)))) |-- (  \<lceil>(0 = (Znth ((string_length dst_str :: int) + 0) (c_string dst_str :: (int list)) 0))\<rceil>\<^sub>p))))"

abbreviation strncat_entail_wit_3_split_goal_spatial :: "bool" where
  "strncat_entail_wit_3_split_goal_spatial \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (n::int) (i::int).
      (((Znth i (c_string dst_str :: (int list)) 0) = 0) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= (string_length dst_str :: int)) \<longrightarrow>
      (\<forall> k::int. (((0 <= k) & (k < i)) \<longrightarrow> ((Znth k dst_str (0::int) :: int) ~= 0))) \<longrightarrow>
      ((  (CharArray.missing_i dest ((string_length dst_str :: int) + 0) (0::int) ((string_length dst_str :: int) + 1) (c_string dst_str :: (int list)))) |-- (  (CharArray.full dest ((string_length dst_str :: int) + 0) (dst_str @ (sublist (0::int) (0::int) src_str :: (int list))))))))"

abbreviation strncat_entail_wit_4 :: "bool" where
  "strncat_entail_wit_4 \<equiv>
    (
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (j < n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((((string_length dst_str :: int) + j) + 1) + 1) (((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))) @ ((0::int) # ([] :: int list))))
  ** (CharArray.undef_seg dest ((((string_length dst_str :: int) + j) + 1) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))) |-- (  \<lceil>(valid_string dst_str)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((((string_length dst_str :: int) + n) + 1) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i = (string_length dst_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= (j + 1))\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>((j + 1) <= (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (CharArray.full dest ((string_length dst_str :: int) + (j + 1)) (dst_str @ (sublist (0::int) (j + 1) src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + (j + 1)) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + (j + 1)) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (n::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (j < n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((((string_length dst_str :: int) + j) + 1) + 1) (((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))) @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((j + 1) <= (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (CharArray.full dest ((string_length dst_str :: int) + (j + 1)) (dst_str @ (sublist (0::int) (j + 1) src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + (j + 1)) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0))))))"

abbreviation strncat_entail_wit_4_split_goal_1 :: "bool" where
  "strncat_entail_wit_4_split_goal_1 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (n::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (j < n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((((string_length dst_str :: int) + j) + 1) + 1) (((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))) @ ((0::int) # ([] :: int list))))) |-- (  \<lceil>((j + 1) <= (string_length src_str :: int))\<rceil>\<^sub>p))))"

abbreviation strncat_entail_wit_4_split_goal_spatial :: "bool" where
  "strncat_entail_wit_4_split_goal_spatial \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (n::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (j < n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((((string_length dst_str :: int) + j) + 1) + 1) (((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))) @ ((0::int) # ([] :: int list))))) |-- (  (CharArray.full dest ((string_length dst_str :: int) + (j + 1)) (dst_str @ (sublist (0::int) (j + 1) src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + (j + 1)) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)))))"

abbreviation strncat_return_wit_1 :: "bool" where
  "strncat_return_wit_1 \<equiv>
    (
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int) (j::int).
      ((j >= n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)) |-- (  EX out::(int list).
  \<lceil>(strncat_result dst_str src_str n out)\<rceil>\<^sub>p &&
  \<lceil>(dest = dest)\<rceil>\<^sub>p
  &&  (store_string dest out)
  ** (CharArray.undef_seg dest ((string_length out :: int) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (n::int) (i::int) (j::int).
      ((j >= n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)) |-- (  EX out::(int list).
  \<lceil>(strncat_result dst_str src_str n out)\<rceil>\<^sub>p
  &&  (CharArray.full dest ((string_length out :: int) + 1) (c_string out :: (int list)))
  ** (CharArray.undef_seg dest ((string_length out :: int) + 1) (((string_length dst_str :: int) + n) + 1)))))))"

abbreviation strncat_return_wit_2 :: "bool" where
  "strncat_return_wit_2 \<equiv>
    (
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) = 0) \<longrightarrow>
      (j < n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)) |-- (  EX out::(int list).
  \<lceil>(strncat_result dst_str src_str n out)\<rceil>\<^sub>p &&
  \<lceil>(dest = dest)\<rceil>\<^sub>p
  &&  (store_string dest out)
  ** (CharArray.undef_seg dest ((string_length out :: int) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)))))) \<or>
(
(\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (n::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) = 0) \<longrightarrow>
      (j < n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + n) + 1))) |-- (  EX out::(int list).
  \<lceil>(strncat_result dst_str src_str n out)\<rceil>\<^sub>p
  &&  (CharArray.full dest ((string_length out :: int) + 1) (c_string out :: (int list)))
  ** (CharArray.undef_seg dest ((string_length out :: int) + 1) (((string_length dst_str :: int) + n) + 1)))))))"

abbreviation strncat_partial_solve_wit_1 :: "bool" where
  "strncat_partial_solve_wit_1 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (j < n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (store_char (dest + (((string_length dst_str :: int) + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))) 0)
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (store_string src src_str)) |-- (  \<lceil>((Znth j (c_string src_str :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < n)\<rceil>\<^sub>p &&
  \<lceil>(valid_string dst_str)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((((string_length dst_str :: int) + n) + 1) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i = (string_length dst_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>(j <= (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (undef_store_char (dest + ((i + j) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** (CharArray.full dest ((string_length dst_str :: int) + j) (dst_str @ (sublist (0::int) j src_str :: (int list))))
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + n) + 1))))))"

abbreviation strncat_partial_solve_wit_2 :: "bool" where
  "strncat_partial_solve_wit_2 \<equiv>
    (\<forall> (dst_str::(int list)) (src_str::(int list)) (dest::int) (src::int) (n::int) (i::int) (j::int).
      (((Znth j (c_string src_str :: (int list)) 0) ~= 0) \<longrightarrow>
      (j < n) \<longrightarrow>
      (valid_string dst_str) \<longrightarrow>
      (valid_string src_str) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((((string_length dst_str :: int) + n) + 1) < INT_MAX) \<longrightarrow>
      (i = (string_length dst_str :: int)) \<longrightarrow>
      (0 <= j) \<longrightarrow>
      (j <= n) \<longrightarrow>
      (j <= (string_length src_str :: int)) \<longrightarrow>
      ((  (CharArray.full dest (((string_length dst_str :: int) + j) + 1) ((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))
  ** (CharArray.undef_seg dest (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + n) + 1))) |-- (  \<lceil>((Znth j (c_string src_str :: (int list)) 0) ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(j < n)\<rceil>\<^sub>p &&
  \<lceil>(valid_string dst_str)\<rceil>\<^sub>p &&
  \<lceil>(valid_string src_str)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((((string_length dst_str :: int) + n) + 1) < INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(i = (string_length dst_str :: int))\<rceil>\<^sub>p &&
  \<lceil>(0 <= j)\<rceil>\<^sub>p &&
  \<lceil>(j <= n)\<rceil>\<^sub>p &&
  \<lceil>(j <= (string_length src_str :: int))\<rceil>\<^sub>p
  &&  (undef_store_char (dest + ((i + (j + 1)) * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_missing_i dest (i + (j + 1)) (((string_length dst_str :: int) + j) + 1) (((string_length dst_str :: int) + n) + 1))
  ** (CharArray.full dest (((string_length dst_str :: int) + j) + 1) ((dst_str @ (sublist (0::int) j src_str :: (int list))) @ ((Znth j (c_string src_str :: (int list)) 0) # ([] :: int list))))
  ** (CharArray.full src ((string_length src_str :: int) + 1) (c_string src_str :: (int list)))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["strncat_result", "CharArray.undef_missing_i", "CharArray.missing_i", "sublist", "Znth", "CharArray.undef_seg", "INT_MAX", "Stdlib_StringLib.valid_string", "c_string", "string_length", "CharArray.full", "(Stdlib_StringLib.store_string CharArray.full)"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + strcat_goal_Operations  + qcp_strategy_1: string_strategy_goal.string_Strategy_Correct 
+
  assumes proof_of_strcat_safety_wit_1: "strcat_safety_wit_1"
  and proof_of_strcat_safety_wit_2: "strcat_safety_wit_2"
  and proof_of_strcat_safety_wit_3: "strcat_safety_wit_3"
  and proof_of_strcat_safety_wit_4: "strcat_safety_wit_4"
  and proof_of_strcat_safety_wit_5: "strcat_safety_wit_5"
  and proof_of_strcat_safety_wit_6: "strcat_safety_wit_6"
  and proof_of_strcat_safety_wit_7: "strcat_safety_wit_7"
  and proof_of_strcat_safety_wit_8: "strcat_safety_wit_8"
  and proof_of_strcat_safety_wit_9: "strcat_safety_wit_9"
  and proof_of_strcat_safety_wit_10: "strcat_safety_wit_10"
  and proof_of_strcat_safety_wit_11: "strcat_safety_wit_11"
  and proof_of_strcat_entail_wit_1: "strcat_entail_wit_1"
  and proof_of_strcat_entail_wit_2: "strcat_entail_wit_2"
  and proof_of_strcat_entail_wit_3: "strcat_entail_wit_3"
  and proof_of_strcat_entail_wit_4: "strcat_entail_wit_4"
  and proof_of_strcat_entail_wit_5: "strcat_entail_wit_5"
  and proof_of_strcat_return_wit_1: "strcat_return_wit_1"
  and proof_of_strcat_partial_solve_wit_1: "strcat_partial_solve_wit_1"
  and proof_of_strcat_partial_solve_wit_2: "strcat_partial_solve_wit_2"
  and proof_of_strncat_safety_wit_1: "strncat_safety_wit_1"
  and proof_of_strncat_safety_wit_2: "strncat_safety_wit_2"
  and proof_of_strncat_safety_wit_3: "strncat_safety_wit_3"
  and proof_of_strncat_safety_wit_4: "strncat_safety_wit_4"
  and proof_of_strncat_safety_wit_5: "strncat_safety_wit_5"
  and proof_of_strncat_safety_wit_6: "strncat_safety_wit_6"
  and proof_of_strncat_safety_wit_7: "strncat_safety_wit_7"
  and proof_of_strncat_safety_wit_8: "strncat_safety_wit_8"
  and proof_of_strncat_safety_wit_9: "strncat_safety_wit_9"
  and proof_of_strncat_safety_wit_10: "strncat_safety_wit_10"
  and proof_of_strncat_safety_wit_11: "strncat_safety_wit_11"
  and proof_of_strncat_entail_wit_1: "strncat_entail_wit_1"
  and proof_of_strncat_entail_wit_2: "strncat_entail_wit_2"
  and proof_of_strncat_entail_wit_3: "strncat_entail_wit_3"
  and proof_of_strncat_entail_wit_4: "strncat_entail_wit_4"
  and proof_of_strncat_return_wit_1: "strncat_return_wit_1"
  and proof_of_strncat_return_wit_2: "strncat_return_wit_2"
  and proof_of_strncat_partial_solve_wit_1: "strncat_partial_solve_wit_1"
  and proof_of_strncat_partial_solve_wit_2: "strncat_partial_solve_wit_2"

end
