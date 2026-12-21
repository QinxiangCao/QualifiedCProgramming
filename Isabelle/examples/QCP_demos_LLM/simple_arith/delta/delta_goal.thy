theory delta_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

named_theorems delta_goal_vc_proofs "Primary VC proofs"

locale delta_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation delta_safety_wit_1 :: "bool" where
  "delta_safety_wit_1 \<equiv>
    (\<forall> (x::int) (y::int).
      ((x < y) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 100) \<longrightarrow>
      (0 <= y) \<longrightarrow>
      (y <= 100) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>((y - x) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (y - x))\<rceil>\<^sub>p))))"

abbreviation delta_safety_wit_2 :: "bool" where
  "delta_safety_wit_2 \<equiv>
    (\<forall> (x::int) (y::int).
      ((x >= y) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 100) \<longrightarrow>
      (0 <= y) \<longrightarrow>
      (y <= 100) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>((x - y) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (x - y))\<rceil>\<^sub>p))))"

abbreviation delta_return_wit_1 :: "bool" where
  "delta_return_wit_1 \<equiv>
    (
(\<forall> (x::int) (y::int).
      ((x >= y) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 100) \<longrightarrow>
      (0 <= y) \<longrightarrow>
      (y <= 100) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((x - y) = (Zabs (x - y)))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int) (y::int).
      ((x >= y) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 100) \<longrightarrow>
      (0 <= y) \<longrightarrow>
      (y <= 100) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((x - y) = (Zabs (x - y)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation delta_return_wit_1_split_goal_1 :: "bool" where
  "delta_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (x::int) (y::int).
      ((x >= y) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 100) \<longrightarrow>
      (0 <= y) \<longrightarrow>
      (y <= 100) \<longrightarrow>
      ((x - y) = (Zabs (x - y)))))"

abbreviation delta_return_wit_2 :: "bool" where
  "delta_return_wit_2 \<equiv>
    (
(\<forall> (x::int) (y::int).
      ((x < y) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 100) \<longrightarrow>
      (0 <= y) \<longrightarrow>
      (y <= 100) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((y - x) = (Zabs (x - y)))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int) (y::int).
      ((x < y) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 100) \<longrightarrow>
      (0 <= y) \<longrightarrow>
      (y <= 100) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((y - x) = (Zabs (x - y)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation delta_return_wit_2_split_goal_1 :: "bool" where
  "delta_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (x::int) (y::int).
      ((x < y) \<longrightarrow>
      (0 <= x) \<longrightarrow>
      (x <= 100) \<longrightarrow>
      (0 <= y) \<longrightarrow>
      (y <= 100) \<longrightarrow>
      ((y - x) = (Zabs (x - y)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Zabs"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + delta_goal_Operations 
+
  assumes proof_of_delta_safety_wit_1: "delta_safety_wit_1"
  and proof_of_delta_safety_wit_2: "delta_safety_wit_2"
  and proof_of_delta_return_wit_1: "delta_return_wit_1"
  and proof_of_delta_return_wit_2: "delta_return_wit_2"

end
