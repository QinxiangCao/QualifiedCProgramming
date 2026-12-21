theory div_test_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "div_test_lib"
begin

named_theorems div_test_goal_vc_proofs "Primary VC proofs"

locale div_test_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation div_test_safety_wit_1 :: "bool" where
  "div_test_safety_wit_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation div_test_safety_wit_2 :: "bool" where
  "div_test_safety_wit_2 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((c = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation div_test_safety_wit_3 :: "bool" where
  "div_test_safety_wit_3 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((c ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''d''))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(((a * b) ~= (-9223372036854775808)) | (c ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(c ~= 0)\<rceil>\<^sub>p))))"

abbreviation div_test_safety_wit_4 :: "bool" where
  "div_test_safety_wit_4 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((c ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  (undef_store_int64 (cenv_variable_address qcp_selected_env ''d''))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>((a * b) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (a * b))\<rceil>\<^sub>p))))"

abbreviation div_test_safety_wit_5 :: "bool" where
  "div_test_safety_wit_5 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((c ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''d'') ((a * b) \<div> c))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation div_test_safety_wit_6 :: "bool" where
  "div_test_safety_wit_6 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((((a * b) \<div> c) < 0) \<longrightarrow>
      (c ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''d'') ((a * b) \<div> c))
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''b'') # INT |-> b)
  ** ((cenv_variable_address qcp_selected_env ''c'') # INT |-> c)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation div_test_return_wit_1 :: "bool" where
  "div_test_return_wit_1 \<equiv>
    (
(\<forall> (a::int) (b::int) (c::int).
      ((((a * b) \<div> c) >= 0) \<longrightarrow>
      (c ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((a * b) \<div> c) = (Pos_Div (a * b) c (0::int) :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (c::int).
      ((((a * b) \<div> c) >= 0) \<longrightarrow>
      (c ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((a * b) \<div> c) = (Pos_Div (a * b) c (0::int) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation div_test_return_wit_1_split_goal_1 :: "bool" where
  "div_test_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((((a * b) \<div> c) >= 0) \<longrightarrow>
      (c ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      (((a * b) \<div> c) = (Pos_Div (a * b) c (0::int) :: int))))"

abbreviation div_test_return_wit_2 :: "bool" where
  "div_test_return_wit_2 \<equiv>
    (
(\<forall> (a::int) (b::int) (c::int).
      ((((a * b) \<div> c) < 0) \<longrightarrow>
      (c ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Pos_Div (a * b) c (0::int) :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (c::int).
      ((((a * b) \<div> c) < 0) \<longrightarrow>
      (c ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Pos_Div (a * b) c (0::int) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation div_test_return_wit_2_split_goal_1 :: "bool" where
  "div_test_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((((a * b) \<div> c) < 0) \<longrightarrow>
      (c ~= 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      (0 = (Pos_Div (a * b) c (0::int) :: int))))"

abbreviation div_test_return_wit_3 :: "bool" where
  "div_test_return_wit_3 \<equiv>
    (
(\<forall> (a::int) (b::int) (c::int).
      ((c = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Pos_Div (a * b) c (0::int) :: int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (b::int) (c::int).
      ((c = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 = (Pos_Div (a * b) (0::int) (0::int) :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation div_test_return_wit_3_split_goal_1 :: "bool" where
  "div_test_return_wit_3_split_goal_1 \<equiv>
    (\<forall> (a::int) (b::int) (c::int).
      ((c = 0) \<longrightarrow>
      (INT_MIN < a) \<longrightarrow>
      (a <= INT_MAX) \<longrightarrow>
      (INT_MIN < b) \<longrightarrow>
      (b <= INT_MAX) \<longrightarrow>
      (INT_MIN < c) \<longrightarrow>
      (c <= INT_MAX) \<longrightarrow>
      (0 = (Pos_Div (a * b) (0::int) (0::int) :: int))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Pos_Div", "INT_MAX", "INT_MIN"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + div_test_goal_Operations 
+
  assumes proof_of_div_test_safety_wit_1: "div_test_safety_wit_1"
  and proof_of_div_test_safety_wit_2: "div_test_safety_wit_2"
  and proof_of_div_test_safety_wit_3: "div_test_safety_wit_3"
  and proof_of_div_test_safety_wit_4: "div_test_safety_wit_4"
  and proof_of_div_test_safety_wit_5: "div_test_safety_wit_5"
  and proof_of_div_test_safety_wit_6: "div_test_safety_wit_6"
  and proof_of_div_test_return_wit_1: "div_test_return_wit_1"
  and proof_of_div_test_return_wit_2: "div_test_return_wit_2"
  and proof_of_div_test_return_wit_3: "div_test_return_wit_3"

end
