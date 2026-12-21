theory P001_1102A_integer_sequence_dividing_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P001_1102A_integer_sequence_dividing_lib"
begin

named_theorems P001_1102A_integer_sequence_dividing_goal_vc_proofs "Primary VC proofs"

locale P001_1102A_integer_sequence_dividing_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 2000000000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)) |-- (  \<lceil>(((n * (n + 1)) ~= (-9223372036854775808)) | ((2::int) ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>((2::int) ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 2000000000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)) |-- (  \<lceil>((n * (n + 1)) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (n * (n + 1)))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 2000000000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)) |-- (  \<lceil>((n + 1) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (n + 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 2000000000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 2000000000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)) |-- (  \<lceil>(2 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 2)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_6 :: "bool" where
  "solver_safety_wit_6 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 2000000000) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)) |-- (  \<lceil>((1::int) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>(((-9223372036854775808::int)) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 2000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec n (((n * (n + 1)) \<div> 2) AND 1))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 2000000000) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec n (((n * (n + 1)) \<div> 2) AND 1))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int).
      ((1 <= n) \<longrightarrow>
      (n <= 2000000000) \<longrightarrow>
      (Spec n (((n * (n + 1)) \<div> 2) AND 1))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Spec"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P001_1102A_integer_sequence_dividing_goal_Operations 
+
  assumes proof_of_solver_safety_wit_1: "solver_safety_wit_1"
  and proof_of_solver_safety_wit_2: "solver_safety_wit_2"
  and proof_of_solver_safety_wit_3: "solver_safety_wit_3"
  and proof_of_solver_safety_wit_4: "solver_safety_wit_4"
  and proof_of_solver_safety_wit_5: "solver_safety_wit_5"
  and proof_of_solver_safety_wit_6: "solver_safety_wit_6"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"

end
