theory P014_1765E_exchange_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "P014_1765E_exchange_lib"
begin

named_theorems P014_1765E_exchange_goal_vc_proofs "Primary VC proofs"

locale P014_1765E_exchange_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation solver_safety_wit_1 :: "bool" where
  "solver_safety_wit_1 \<equiv>
    (\<forall> (n::int) (a::int) (b::int).
      ((a > b) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10000000) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= 50) \<longrightarrow>
      (1 <= b) \<longrightarrow>
      (b <= 50) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_2 :: "bool" where
  "solver_safety_wit_2 \<equiv>
    (\<forall> (n::int) (a::int) (b::int).
      ((a <= b) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10000000) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= 50) \<longrightarrow>
      (1 <= b) \<longrightarrow>
      (b <= 50) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)) |-- (  \<lceil>((((n + a) - 1) ~= (-9223372036854775808)) | (a ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(a ~= 0)\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_3 :: "bool" where
  "solver_safety_wit_3 \<equiv>
    (\<forall> (n::int) (a::int) (b::int).
      ((a <= b) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10000000) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= 50) \<longrightarrow>
      (1 <= b) \<longrightarrow>
      (b <= 50) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)) |-- (  \<lceil>(((n + a) - 1) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= ((n + a) - 1))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_4 :: "bool" where
  "solver_safety_wit_4 \<equiv>
    (\<forall> (n::int) (a::int) (b::int).
      ((a <= b) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10000000) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= 50) \<longrightarrow>
      (1 <= b) \<longrightarrow>
      (b <= 50) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)) |-- (  \<lceil>((n + a) <= 9223372036854775807)\<rceil>\<^sub>p &&
  \<lceil>((-9223372036854775808) <= (n + a))\<rceil>\<^sub>p))))"

abbreviation solver_safety_wit_5 :: "bool" where
  "solver_safety_wit_5 \<equiv>
    (\<forall> (n::int) (a::int) (b::int).
      ((a <= b) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10000000) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= 50) \<longrightarrow>
      (1 <= b) \<longrightarrow>
      (b <= 50) \<longrightarrow>
      ((  (store_int64 (cenv_variable_address qcp_selected_env ''n'') n)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''a'') a)
  ** (store_int64 (cenv_variable_address qcp_selected_env ''b'') b)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation solver_return_wit_1 :: "bool" where
  "solver_return_wit_1 \<equiv>
    (
(\<forall> (n::int) (a::int) (b::int).
      ((a <= b) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10000000) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= 50) \<longrightarrow>
      (1 <= b) \<longrightarrow>
      (b <= 50) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec n a b (((n + a) - 1) \<div> a))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (n::int) (a::int) (b::int).
      ((a <= b) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10000000) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= 50) \<longrightarrow>
      (1 <= b) \<longrightarrow>
      (b <= 50) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec n a b (((n + a) - 1) \<div> a))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_1_split_goal_1 :: "bool" where
  "solver_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (n::int) (a::int) (b::int).
      ((a <= b) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10000000) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= 50) \<longrightarrow>
      (1 <= b) \<longrightarrow>
      (b <= 50) \<longrightarrow>
      (Spec n a b (((n + a) - 1) \<div> a))))"

abbreviation solver_return_wit_2 :: "bool" where
  "solver_return_wit_2 \<equiv>
    (
(\<forall> (n::int) (a::int) (b::int).
      ((a > b) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10000000) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= 50) \<longrightarrow>
      (1 <= b) \<longrightarrow>
      (b <= 50) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec n a b (1::int))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (n::int) (a::int) (b::int).
      ((a > b) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10000000) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= 50) \<longrightarrow>
      (1 <= b) \<longrightarrow>
      (b <= 50) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(Spec n a b (1::int))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation solver_return_wit_2_split_goal_1 :: "bool" where
  "solver_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (n::int) (a::int) (b::int).
      ((a > b) \<longrightarrow>
      (1 <= n) \<longrightarrow>
      (n <= 10000000) \<longrightarrow>
      (1 <= a) \<longrightarrow>
      (a <= 50) \<longrightarrow>
      (1 <= b) \<longrightarrow>
      (b <= 50) \<longrightarrow>
      (Spec n a b (1::int))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Spec"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + P014_1765E_exchange_goal_Operations 
+
  assumes proof_of_solver_safety_wit_1: "solver_safety_wit_1"
  and proof_of_solver_safety_wit_2: "solver_safety_wit_2"
  and proof_of_solver_safety_wit_3: "solver_safety_wit_3"
  and proof_of_solver_safety_wit_4: "solver_safety_wit_4"
  and proof_of_solver_safety_wit_5: "solver_safety_wit_5"
  and proof_of_solver_return_wit_1: "solver_return_wit_1"
  and proof_of_solver_return_wit_2: "solver_return_wit_2"

end
