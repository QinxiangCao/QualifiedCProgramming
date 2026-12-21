theory modular_inverse_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "modular_inverse_lib"
begin

named_theorems modular_inverse_goal_vc_proofs "Primary VC proofs"

locale modular_inverse_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation modular_inverse_safety_wit_1 :: "bool" where
  "modular_inverse_safety_wit_1 \<equiv>
    (\<forall> (a::int) (modulus::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd a modulus)) \<longrightarrow>
      (((a * x_v) + (modulus * y_v)) = (Zgcd a modulus)) \<longrightarrow>
      (1 < modulus) \<longrightarrow>
      (0 < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      ((Zgcd a modulus) = 1) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''inverse'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_v)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)) |-- (  \<lceil>((x_v ~= (INT_MIN)) | (modulus ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(modulus ~= 0)\<rceil>\<^sub>p))))"

abbreviation modular_inverse_safety_wit_2 :: "bool" where
  "modular_inverse_safety_wit_2 \<equiv>
    (\<forall> (a::int) (modulus::int) (retval::int) (x_v::int) (y_v::int).
      ((retval = (Zgcd a modulus)) \<longrightarrow>
      (((a * x_v) + (modulus * y_v)) = (Zgcd a modulus)) \<longrightarrow>
      (1 < modulus) \<longrightarrow>
      (0 < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      ((Zgcd a modulus) = 1) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''inverse'') # INT |-> (x_v % modulus))
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_v)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation modular_inverse_safety_wit_3 :: "bool" where
  "modular_inverse_safety_wit_3 \<equiv>
    (\<forall> (a::int) (modulus::int) (retval::int) (x_v::int) (y_v::int).
      (((x_v % modulus) < 0) \<longrightarrow>
      (retval = (Zgcd a modulus)) \<longrightarrow>
      (((a * x_v) + (modulus * y_v)) = (Zgcd a modulus)) \<longrightarrow>
      (1 < modulus) \<longrightarrow>
      (0 < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      ((Zgcd a modulus) = 1) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''inverse'') # INT |-> (x_v % modulus))
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x_v)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y_v)
  ** ((cenv_variable_address qcp_selected_env ''g'') # INT |-> retval)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)) |-- (  \<lceil>(((x_v % modulus) + modulus) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((x_v % modulus) + modulus))\<rceil>\<^sub>p))))"

abbreviation modular_inverse_return_wit_1 :: "bool" where
  "modular_inverse_return_wit_1 \<equiv>
    (
(\<forall> (a::int) (modulus::int) (retval::int) (x_v::int) (y_v::int).
      (((x_v % modulus) < 0) \<longrightarrow>
      (retval = (Zgcd a modulus)) \<longrightarrow>
      (((a * x_v) + (modulus * y_v)) = (Zgcd a modulus)) \<longrightarrow>
      (1 < modulus) \<longrightarrow>
      (0 < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      ((Zgcd a modulus) = 1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 <= ((x_v % modulus) + modulus))\<rceil>\<^sub>p &&
  \<lceil>(((x_v % modulus) + modulus) < modulus)\<rceil>\<^sub>p &&
  \<lceil>(ModularInverse a modulus ((x_v % modulus) + modulus))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (modulus::int) (retval::int) (x_v::int) (y_v::int).
      (((x_v % modulus) < 0) \<longrightarrow>
      (retval = (Zgcd a modulus)) \<longrightarrow>
      (((a * x_v) + (modulus * y_v)) = (Zgcd a modulus)) \<longrightarrow>
      (1 < modulus) \<longrightarrow>
      (0 < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      ((Zgcd a modulus) = 1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularInverse a modulus ((x_v % modulus) + modulus))\<rceil>\<^sub>p &&
  \<lceil>(0 <= ((x_v % modulus) + modulus))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation modular_inverse_return_wit_1_split_goal_1 :: "bool" where
  "modular_inverse_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (a::int) (modulus::int) (retval::int) (x_v::int) (y_v::int).
      (((x_v % modulus) < 0) \<longrightarrow>
      (retval = (Zgcd a modulus)) \<longrightarrow>
      (((a * x_v) + (modulus * y_v)) = (Zgcd a modulus)) \<longrightarrow>
      (1 < modulus) \<longrightarrow>
      (0 < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      ((Zgcd a modulus) = 1) \<longrightarrow>
      (ModularInverse a modulus ((x_v % modulus) + modulus))))"

abbreviation modular_inverse_return_wit_1_split_goal_2 :: "bool" where
  "modular_inverse_return_wit_1_split_goal_2 \<equiv>
    (\<forall> (a::int) (modulus::int) (retval::int) (x_v::int) (y_v::int).
      (((x_v % modulus) < 0) \<longrightarrow>
      (retval = (Zgcd a modulus)) \<longrightarrow>
      (((a * x_v) + (modulus * y_v)) = (Zgcd a modulus)) \<longrightarrow>
      (1 < modulus) \<longrightarrow>
      (0 < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      ((Zgcd a modulus) = 1) \<longrightarrow>
      (0 <= ((x_v % modulus) + modulus))))"

abbreviation modular_inverse_return_wit_2 :: "bool" where
  "modular_inverse_return_wit_2 \<equiv>
    (
(\<forall> (a::int) (modulus::int) (retval::int) (x_v::int) (y_v::int).
      (((x_v % modulus) >= 0) \<longrightarrow>
      (retval = (Zgcd a modulus)) \<longrightarrow>
      (((a * x_v) + (modulus * y_v)) = (Zgcd a modulus)) \<longrightarrow>
      (1 < modulus) \<longrightarrow>
      (0 < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      ((Zgcd a modulus) = 1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 <= (x_v % modulus))\<rceil>\<^sub>p &&
  \<lceil>((x_v % modulus) < modulus)\<rceil>\<^sub>p &&
  \<lceil>(ModularInverse a modulus (x_v % modulus))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (a::int) (modulus::int) (retval::int) (x_v::int) (y_v::int).
      (((x_v % modulus) >= 0) \<longrightarrow>
      (retval = (Zgcd a modulus)) \<longrightarrow>
      (((a * x_v) + (modulus * y_v)) = (Zgcd a modulus)) \<longrightarrow>
      (1 < modulus) \<longrightarrow>
      (0 < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      ((Zgcd a modulus) = 1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(ModularInverse a modulus (x_v % modulus))\<rceil>\<^sub>p &&
  \<lceil>((x_v % modulus) < modulus)\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation modular_inverse_return_wit_2_split_goal_1 :: "bool" where
  "modular_inverse_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (a::int) (modulus::int) (retval::int) (x_v::int) (y_v::int).
      (((x_v % modulus) >= 0) \<longrightarrow>
      (retval = (Zgcd a modulus)) \<longrightarrow>
      (((a * x_v) + (modulus * y_v)) = (Zgcd a modulus)) \<longrightarrow>
      (1 < modulus) \<longrightarrow>
      (0 < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      ((Zgcd a modulus) = 1) \<longrightarrow>
      (ModularInverse a modulus (x_v % modulus))))"

abbreviation modular_inverse_return_wit_2_split_goal_2 :: "bool" where
  "modular_inverse_return_wit_2_split_goal_2 \<equiv>
    (\<forall> (a::int) (modulus::int) (retval::int) (x_v::int) (y_v::int).
      (((x_v % modulus) >= 0) \<longrightarrow>
      (retval = (Zgcd a modulus)) \<longrightarrow>
      (((a * x_v) + (modulus * y_v)) = (Zgcd a modulus)) \<longrightarrow>
      (1 < modulus) \<longrightarrow>
      (0 < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      ((Zgcd a modulus) = 1) \<longrightarrow>
      ((x_v % modulus) < modulus)))"

abbreviation modular_inverse_partial_solve_wit_1_pure :: "bool" where
  "modular_inverse_partial_solve_wit_1_pure \<equiv>
    (\<forall> (a::int) (modulus::int).
      ((1 < modulus) \<longrightarrow>
      (0 < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      ((Zgcd a modulus) = 1) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''g'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''x'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''a'') # INT |-> a)
  ** ((cenv_variable_address qcp_selected_env ''modulus'') # INT |-> modulus)) |-- (  \<lceil>(modulus <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(a <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation modular_inverse_partial_solve_wit_1_aux :: "bool" where
  "modular_inverse_partial_solve_wit_1_aux \<equiv>
    (\<forall> (a::int) (modulus::int).
      ((1 < modulus) \<longrightarrow>
      (0 < a) \<longrightarrow>
      (a < modulus) \<longrightarrow>
      ((Zgcd a modulus) = 1) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(INT_MIN < a)\<rceil>\<^sub>p &&
  \<lceil>(a <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < modulus)\<rceil>\<^sub>p &&
  \<lceil>(modulus <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(1 < modulus)\<rceil>\<^sub>p &&
  \<lceil>(0 < a)\<rceil>\<^sub>p &&
  \<lceil>(a < modulus)\<rceil>\<^sub>p &&
  \<lceil>((Zgcd a modulus) = 1)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation modular_inverse_partial_solve_wit_1 :: "bool" where
  "modular_inverse_partial_solve_wit_1 \<equiv>
    (modular_inverse_partial_solve_wit_1_pure) \<longrightarrow> (modular_inverse_partial_solve_wit_1_aux)"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MIN", "INT_MAX", "ModularInverse", "Zgcd"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + modular_inverse_goal_Operations 
+
  assumes proof_of_modular_inverse_safety_wit_1: "modular_inverse_safety_wit_1"
  and proof_of_modular_inverse_safety_wit_2: "modular_inverse_safety_wit_2"
  and proof_of_modular_inverse_safety_wit_3: "modular_inverse_safety_wit_3"
  and proof_of_modular_inverse_return_wit_1: "modular_inverse_return_wit_1"
  and proof_of_modular_inverse_return_wit_2: "modular_inverse_return_wit_2"
  and proof_of_modular_inverse_partial_solve_wit_1_pure: "modular_inverse_partial_solve_wit_1_pure"
  and proof_of_modular_inverse_partial_solve_wit_1: "modular_inverse_partial_solve_wit_1"

end
