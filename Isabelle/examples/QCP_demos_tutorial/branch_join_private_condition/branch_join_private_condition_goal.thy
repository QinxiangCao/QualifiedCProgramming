theory branch_join_private_condition_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "branch_join_private_condition_lib"
begin

named_theorems branch_join_private_condition_goal_vc_proofs "Primary VC proofs"

locale branch_join_private_condition_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation f_safety_wit_1 :: "bool" where
  "f_safety_wit_1 \<equiv>
    (\<forall> (x::int).
      ((x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>((x ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation f_safety_wit_2 :: "bool" where
  "f_safety_wit_2 \<equiv>
    (\<forall> (x::int).
      ((x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation f_safety_wit_3 :: "bool" where
  "f_safety_wit_3 \<equiv>
    (\<forall> (x::int).
      ((x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation f_safety_wit_4 :: "bool" where
  "f_safety_wit_4 \<equiv>
    (\<forall> (x::int).
      (((x % 2) = 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>((x ~= (INT_MIN)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation f_safety_wit_5 :: "bool" where
  "f_safety_wit_5 \<equiv>
    (\<forall> (x::int).
      (((x % 2) = 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation f_safety_wit_6 :: "bool" where
  "f_safety_wit_6 \<equiv>
    (\<forall> (x::int).
      (((x % 2) ~= 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>(((3 * x) + 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((3 * x) + 1))\<rceil>\<^sub>p))))"

abbreviation f_safety_wit_7 :: "bool" where
  "f_safety_wit_7 \<equiv>
    (\<forall> (x::int).
      (((x % 2) ~= 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>((3 * x) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (3 * x))\<rceil>\<^sub>p))))"

abbreviation f_safety_wit_8 :: "bool" where
  "f_safety_wit_8 \<equiv>
    (\<forall> (x::int).
      (((x % 2) ~= 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>(3 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 3)\<rceil>\<^sub>p))))"

abbreviation f_safety_wit_9 :: "bool" where
  "f_safety_wit_9 \<equiv>
    (\<forall> (x::int).
      (((x % 2) ~= 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation f_safety_wit_10 :: "bool" where
  "f_safety_wit_10 \<equiv>
    (\<forall> (x::int).
      (((step x :: int) = (step x :: int)) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> (step x :: int))) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation f_entail_wit_1_1 :: "bool" where
  "f_entail_wit_1_1 \<equiv>
    (
(\<forall> (x::int).
      (((x % 2) = 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> (x \<div> 2))) |-- (  \<lceil>((step x :: int) = (step x :: int))\<rceil>\<^sub>p &&
  \<lceil>(x > 0)\<rceil>\<^sub>p &&
  \<lceil>(x <= 715827882)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> (step x :: int))))))) \<or>
(
(\<forall> (x::int).
      (((x % 2) = 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((x \<div> 2) = (step x :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation f_entail_wit_1_1_split_goal_1 :: "bool" where
  "f_entail_wit_1_1_split_goal_1 \<equiv>
    (\<forall> (x::int).
      (((x % 2) = 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((x \<div> 2) = (step x :: int))))"

abbreviation f_entail_wit_1_2 :: "bool" where
  "f_entail_wit_1_2 \<equiv>
    (
(\<forall> (x::int).
      (((x % 2) ~= 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> ((3 * x) + 1))) |-- (  \<lceil>((step x :: int) = (step x :: int))\<rceil>\<^sub>p &&
  \<lceil>(x > 0)\<rceil>\<^sub>p &&
  \<lceil>(x <= 715827882)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> (step x :: int))))))) \<or>
(
(\<forall> (x::int).
      (((x % 2) ~= 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(((3 * x) + 1) = (step x :: int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation f_entail_wit_1_2_split_goal_1 :: "bool" where
  "f_entail_wit_1_2_split_goal_1 \<equiv>
    (\<forall> (x::int).
      (((x % 2) ~= 0) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      (((3 * x) + 1) = (step x :: int))))"

abbreviation f_return_wit_1 :: "bool" where
  "f_return_wit_1 \<equiv>
    (\<forall> (x::int).
      (((step x :: int) = (step x :: int)) \<longrightarrow>
      (x > 0) \<longrightarrow>
      (x <= 715827882) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((0::int) = 0)\<rceil>\<^sub>p
  &&  emp))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["step"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + branch_join_private_condition_goal_Operations 
+
  assumes proof_of_f_safety_wit_1: "f_safety_wit_1"
  and proof_of_f_safety_wit_2: "f_safety_wit_2"
  and proof_of_f_safety_wit_3: "f_safety_wit_3"
  and proof_of_f_safety_wit_4: "f_safety_wit_4"
  and proof_of_f_safety_wit_5: "f_safety_wit_5"
  and proof_of_f_safety_wit_6: "f_safety_wit_6"
  and proof_of_f_safety_wit_7: "f_safety_wit_7"
  and proof_of_f_safety_wit_8: "f_safety_wit_8"
  and proof_of_f_safety_wit_9: "f_safety_wit_9"
  and proof_of_f_safety_wit_10: "f_safety_wit_10"
  and proof_of_f_entail_wit_1_1: "f_entail_wit_1_1"
  and proof_of_f_entail_wit_1_2: "f_entail_wit_1_2"
  and proof_of_f_return_wit_1: "f_return_wit_1"

end
