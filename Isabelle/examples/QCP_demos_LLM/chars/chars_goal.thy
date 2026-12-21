theory chars_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

named_theorems chars_goal_vc_proofs "Primary VC proofs"

locale chars_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation chars_initialize_safety_wit_1 :: "bool" where
  "chars_initialize_safety_wit_1 \<equiv>
    (\<forall> (a::int) (n::int) (m::int).
      ((0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''i'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)
  ** (store_char (cenv_variable_address qcp_selected_env ''m'') m)
  ** (CharArray.undef_full a n)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation chars_initialize_safety_wit_2 :: "bool" where
  "chars_initialize_safety_wit_2 \<equiv>
    (\<forall> (a::int) (n::int) (m::int) (i::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  (CharArray.full a (i + 1) ((repeat_Z m i :: (int list)) @ (m # ([] :: int list))))
  ** (CharArray.undef_seg a (i + 1) n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** (store_char (cenv_variable_address qcp_selected_env ''m'') m)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>((i + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (i + 1))\<rceil>\<^sub>p))))"

abbreviation chars_initialize_safety_wit_3 :: "bool" where
  "chars_initialize_safety_wit_3 \<equiv>
    (\<forall> (a::int) (n::int) (m::int) (i::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  (CharArray.full a (i + 1) ((repeat_Z m i :: (int list)) @ (m # ([] :: int list))))
  ** (CharArray.undef_seg a (i + 1) n)
  ** ((cenv_variable_address qcp_selected_env ''i'') # INT |-> i)
  ** ((cenv_variable_address qcp_selected_env ''a'') # PTR |-> a)
  ** (store_char (cenv_variable_address qcp_selected_env ''m'') m)
  ** ((cenv_variable_address qcp_selected_env ''n'') # INT |-> n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation chars_initialize_entail_wit_1 :: "bool" where
  "chars_initialize_entail_wit_1 \<equiv>
    (
(\<forall> (a::int) (n::int) (m::int).
      ((0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  (CharArray.undef_full a n)) |-- (  \<lceil>((0::int) <= 0)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p
  &&  (CharArray.full a (0::int) (repeat_Z m (0::int) :: (int list)))
  ** (CharArray.undef_seg a (0::int) n)))))) \<or>
(
(\<forall> (n::int) (m::int).
      ((0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((repeat_Z m (0::int) :: (int list)) = ([] :: int list))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation chars_initialize_entail_wit_1_split_goal_1 :: "bool" where
  "chars_initialize_entail_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (m::int).
      ((0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((repeat_Z m (0::int) :: (int list)) = ([] :: int list))))"

abbreviation chars_initialize_entail_wit_2 :: "bool" where
  "chars_initialize_entail_wit_2 \<equiv>
    (
(\<forall> (a::int) (n::int) (m::int) (i::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  (CharArray.full a (i + 1) ((repeat_Z m i :: (int list)) @ (m # ([] :: int list))))
  ** (CharArray.undef_seg a (i + 1) n)) |-- (  \<lceil>(0 <= (i + 1))\<rceil>\<^sub>p &&
  \<lceil>((i + 1) <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p
  &&  (CharArray.full a (i + 1) (repeat_Z m (i + 1) :: (int list)))
  ** (CharArray.undef_seg a (i + 1) n)))))) \<or>
(
(\<forall> (n::int) (m::int) (i::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((repeat_Z m i :: (int list)) @ (m # ([] :: int list))) = (repeat_Z m (i + 1) :: (int list)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation chars_initialize_entail_wit_2_split_goal_1 :: "bool" where
  "chars_initialize_entail_wit_2_split_goal_1 \<equiv>
    (\<forall> (n::int) (m::int) (i::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      (((repeat_Z m i :: (int list)) @ (m # ([] :: int list))) = (repeat_Z m (i + 1) :: (int list)))))"

abbreviation chars_initialize_return_wit_1 :: "bool" where
  "chars_initialize_return_wit_1 \<equiv>
    (
(\<forall> (a::int) (n::int) (m::int) (i::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  (CharArray.full a i (repeat_Z m i :: (int list)))
  ** (CharArray.undef_seg a i n)) |-- (  (CharArray.full a n (repeat_Z m n :: (int list)))))))) \<or>
(
(\<forall> (a::int) (n::int) (m::int) (i::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  (CharArray.full a i (repeat_Z m i :: (int list)))) |-- (  (CharArray.full a n (repeat_Z m n :: (int list))))))))"

abbreviation chars_initialize_return_wit_1_split_goal_spatial :: "bool" where
  "chars_initialize_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (a::int) (n::int) (m::int) (i::int).
      ((i >= n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  (CharArray.full a i (repeat_Z m i :: (int list)))) |-- (  (CharArray.full a n (repeat_Z m n :: (int list)))))))"

abbreviation chars_initialize_partial_solve_wit_1 :: "bool" where
  "chars_initialize_partial_solve_wit_1 \<equiv>
    (\<forall> (a::int) (n::int) (m::int) (i::int).
      ((i < n) \<longrightarrow>
      (0 <= i) \<longrightarrow>
      (i <= n) \<longrightarrow>
      (0 <= n) \<longrightarrow>
      (n < INT_MAX) \<longrightarrow>
      ((  (CharArray.full a i (repeat_Z m i :: (int list)))
  ** (CharArray.undef_seg a i n)) |-- (  \<lceil>(i < n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= i)\<rceil>\<^sub>p &&
  \<lceil>(i <= n)\<rceil>\<^sub>p &&
  \<lceil>(0 <= n)\<rceil>\<^sub>p &&
  \<lceil>(n < INT_MAX)\<rceil>\<^sub>p
  &&  (undef_store_char (a + (i * (sizeof_for_arch CArch.Arch32.ptr_size qcp_selected_env (FET_char)))))
  ** (CharArray.undef_seg a (i + 1) n)
  ** (CharArray.full a i (repeat_Z m i :: (int list)))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["CharArray.undef_seg", "repeat_Z", "CharArray.full", "CharArray.undef_full", "INT_MAX"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + chars_goal_Operations 
+
  assumes proof_of_chars_initialize_safety_wit_1: "chars_initialize_safety_wit_1"
  and proof_of_chars_initialize_safety_wit_2: "chars_initialize_safety_wit_2"
  and proof_of_chars_initialize_safety_wit_3: "chars_initialize_safety_wit_3"
  and proof_of_chars_initialize_entail_wit_1: "chars_initialize_entail_wit_1"
  and proof_of_chars_initialize_entail_wit_2: "chars_initialize_entail_wit_2"
  and proof_of_chars_initialize_return_wit_1: "chars_initialize_return_wit_1"
  and proof_of_chars_initialize_partial_solve_wit_1: "chars_initialize_partial_solve_wit_1"

end
