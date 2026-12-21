theory abs_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "abs_c_program"
begin

named_theorems abs_goal_vc_proofs "Primary VC proofs"

locale abs_goal_Operations = QCP32BE_Operations  + CEnv abs_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> abs_c_program.ProgramCEnv"

abbreviation abs_safety_wit_1 :: "bool" where
  "abs_safety_wit_1 \<equiv>
    (\<forall> (x::int).
      ((INT_MIN < x) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation abs_safety_wit_2 :: "bool" where
  "abs_safety_wit_2 \<equiv>
    (\<forall> (x::int).
      ((x < 0) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)) |-- (  \<lceil>(x ~= (INT_MIN))\<rceil>\<^sub>p))))"

abbreviation abs_return_wit_1 :: "bool" where
  "abs_return_wit_1 \<equiv>
    (
(\<forall> (x::int).
      ((x >= 0) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(x = (Zabs x))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int).
      ((x >= 0) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(x = (Zabs x))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation abs_return_wit_1_split_goal_1 :: "bool" where
  "abs_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (x::int).
      ((x >= 0) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (x = (Zabs x))))"

abbreviation abs_return_wit_2 :: "bool" where
  "abs_return_wit_2 \<equiv>
    (
(\<forall> (x::int).
      ((x < 0) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((-x) = (Zabs x))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int).
      ((x < 0) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>((-x) = (Zabs x))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation abs_return_wit_2_split_goal_1 :: "bool" where
  "abs_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (x::int).
      ((x < 0) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      ((-x) = (Zabs x))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["Zabs", "INT_MAX", "INT_MIN"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + abs_goal_Operations 
+
  assumes proof_of_abs_safety_wit_1: "abs_safety_wit_1"
  and proof_of_abs_safety_wit_2: "abs_safety_wit_2"
  and proof_of_abs_return_wit_1: "abs_return_wit_1"
  and proof_of_abs_return_wit_2: "abs_return_wit_2"

end
