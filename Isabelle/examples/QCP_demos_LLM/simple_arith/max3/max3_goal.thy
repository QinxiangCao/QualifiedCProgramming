theory max3_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

named_theorems max3_goal_vc_proofs "Primary VC proofs"

locale max3_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation max3_return_wit_1 :: "bool" where
  "max3_return_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (z::int).
      ((x >= z) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (INT_MIN <= x) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (INT_MIN <= y) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (INT_MIN <= z) \<longrightarrow>
      (z <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(x >= x)\<rceil>\<^sub>p &&
  \<lceil>(x >= y)\<rceil>\<^sub>p &&
  \<lceil>(x >= z)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation max3_return_wit_2 :: "bool" where
  "max3_return_wit_2 \<equiv>
    (\<forall> (x::int) (y::int) (z::int).
      ((x < z) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (INT_MIN <= x) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (INT_MIN <= y) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (INT_MIN <= z) \<longrightarrow>
      (z <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(z >= x)\<rceil>\<^sub>p &&
  \<lceil>(z >= y)\<rceil>\<^sub>p &&
  \<lceil>(z >= z)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation max3_return_wit_3 :: "bool" where
  "max3_return_wit_3 \<equiv>
    (\<forall> (x::int) (y::int) (z::int).
      ((y >= z) \<longrightarrow>
      (x < y) \<longrightarrow>
      (INT_MIN <= x) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (INT_MIN <= y) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (INT_MIN <= z) \<longrightarrow>
      (z <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(y >= x)\<rceil>\<^sub>p &&
  \<lceil>(y >= y)\<rceil>\<^sub>p &&
  \<lceil>(y >= z)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation max3_return_wit_4 :: "bool" where
  "max3_return_wit_4 \<equiv>
    (\<forall> (x::int) (y::int) (z::int).
      ((y < z) \<longrightarrow>
      (x < y) \<longrightarrow>
      (INT_MIN <= x) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (INT_MIN <= y) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (INT_MIN <= z) \<longrightarrow>
      (z <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(z >= x)\<rceil>\<^sub>p &&
  \<lceil>(z >= y)\<rceil>\<^sub>p &&
  \<lceil>(z >= z)\<rceil>\<^sub>p
  &&  emp))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MAX", "INT_MIN"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + max3_goal_Operations 
+
  assumes proof_of_max3_return_wit_1: "max3_return_wit_1"
  and proof_of_max3_return_wit_2: "max3_return_wit_2"
  and proof_of_max3_return_wit_3: "max3_return_wit_3"
  and proof_of_max3_return_wit_4: "max3_return_wit_4"

end
