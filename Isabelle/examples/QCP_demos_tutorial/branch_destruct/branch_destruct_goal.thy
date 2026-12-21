theory branch_destruct_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

named_theorems branch_destruct_goal_vc_proofs "Primary VC proofs"

locale branch_destruct_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation example_safety_wit_1 :: "bool" where
  "example_safety_wit_1 \<equiv>
    (\<forall> (x::int) (y::int).
      ((x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>(((False | (True & (x < y))) | (True & (x = y))) | (True & (x > y)))\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_2_Less :: "bool" where
  "example_safety_wit_2_Less \<equiv>
    (\<forall> (x::int) (y::int).
      ((x < 50) \<longrightarrow>
      (x < y) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>((False | (True & (x < 25))) | (True & (x < 50)))\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_3_Less25 :: "bool" where
  "example_safety_wit_3_Less25 \<equiv>
    (\<forall> (x::int) (y::int).
      ((x = y) \<longrightarrow>
      (x < 50) \<longrightarrow>
      (x < y) \<longrightarrow>
      (x < 25) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_4_Less50 :: "bool" where
  "example_safety_wit_4_Less50 \<equiv>
    (\<forall> (x::int) (y::int).
      ((x = y) \<longrightarrow>
      (x < 50) \<longrightarrow>
      (x < y) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_5_Eq :: "bool" where
  "example_safety_wit_5_Eq \<equiv>
    (\<forall> (x::int) (y::int).
      ((x ~= y) \<longrightarrow>
      (x < 50) \<longrightarrow>
      (x = y) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation example_safety_wit_6_Greater :: "bool" where
  "example_safety_wit_6_Greater \<equiv>
    (\<forall> (x::int) (y::int).
      ((x = y) \<longrightarrow>
      (x < 50) \<longrightarrow>
      (x > y) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>False\<rceil>\<^sub>p))))"

abbreviation example_return_wit_1_Less25 :: "bool" where
  "example_return_wit_1_Less25 \<equiv>
    (\<forall> (x::int) (y::int).
      ((x ~= y) \<longrightarrow>
      (x < 50) \<longrightarrow>
      (x < y) \<longrightarrow>
      (x < 25) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(x ~= y)\<rceil>\<^sub>p &&
  \<lceil>((0::int) = 0)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation example_return_wit_2_Less50 :: "bool" where
  "example_return_wit_2_Less50 \<equiv>
    (\<forall> (x::int) (y::int).
      ((x ~= y) \<longrightarrow>
      (x < 50) \<longrightarrow>
      (x < y) \<longrightarrow>
      (x < 50) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(x ~= y)\<rceil>\<^sub>p &&
  \<lceil>((0::int) = 0)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation example_return_wit_3_Eq :: "bool" where
  "example_return_wit_3_Eq \<equiv>
    (\<forall> (x::int) (y::int).
      ((x = y) \<longrightarrow>
      (x < 50) \<longrightarrow>
      (x = y) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(x = y)\<rceil>\<^sub>p &&
  \<lceil>((1::int) = 1)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation example_return_wit_4_Greater :: "bool" where
  "example_return_wit_4_Greater \<equiv>
    (\<forall> (x::int) (y::int).
      ((x ~= y) \<longrightarrow>
      (x < 50) \<longrightarrow>
      (x > y) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(x ~= y)\<rceil>\<^sub>p &&
  \<lceil>((0::int) = 0)\<rceil>\<^sub>p
  &&  emp))))"

ML_val \<open>Printer_External_Syntax.check @{context} []\<close>

end

locale VC_Correct = QCP32BE_Rules  + branch_destruct_goal_Operations 
+
  assumes proof_of_example_safety_wit_1: "example_safety_wit_1"
  and proof_of_example_safety_wit_2_Less: "example_safety_wit_2_Less"
  and proof_of_example_safety_wit_3_Less25: "example_safety_wit_3_Less25"
  and proof_of_example_safety_wit_4_Less50: "example_safety_wit_4_Less50"
  and proof_of_example_safety_wit_5_Eq: "example_safety_wit_5_Eq"
  and proof_of_example_safety_wit_6_Greater: "example_safety_wit_6_Greater"
  and proof_of_example_return_wit_1_Less25: "example_return_wit_1_Less25"
  and proof_of_example_return_wit_2_Less50: "example_return_wit_2_Less50"
  and proof_of_example_return_wit_3_Eq: "example_return_wit_3_Eq"
  and proof_of_example_return_wit_4_Greater: "example_return_wit_4_Greater"

end
