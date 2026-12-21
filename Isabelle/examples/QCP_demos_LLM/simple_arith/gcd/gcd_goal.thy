theory gcd_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

named_theorems gcd_goal_vc_proofs "Primary VC proofs"

locale gcd_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation gcd_safety_wit_1 :: "bool" where
  "gcd_safety_wit_1 \<equiv>
    (\<forall> (x::int) (y::int).
      ((x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (INT_MIN < y) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation gcd_safety_wit_2 :: "bool" where
  "gcd_safety_wit_2 \<equiv>
    (\<forall> (x::int) (y::int).
      ((y ~= 0) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (INT_MIN < y) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>((x ~= (INT_MIN)) | (y ~= (-1)))\<rceil>\<^sub>p &&
  \<lceil>(y ~= 0)\<rceil>\<^sub>p))))"

abbreviation gcd_entail_wit_1 :: "bool" where
  "gcd_entail_wit_1 \<equiv>
    (\<forall> (x::int) (y::int).
      ((INT_MIN < x) \<longrightarrow>
      (INT_MIN < y) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>(x <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(y <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(y >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < x)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < y)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)))))"

abbreviation gcd_return_wit_1 :: "bool" where
  "gcd_return_wit_1 \<equiv>
    (
(\<forall> (x::int) (y::int) (retval::int).
      ((retval = (Zgcd y (x % y))) \<longrightarrow>
      (y ~= 0) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (INT_MIN < y) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(retval = (Zgcd x y))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int) (y::int) (retval::int).
      ((retval = (Zgcd y (x % y))) \<longrightarrow>
      (y ~= 0) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (INT_MIN < y) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(retval = (Zgcd x y))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation gcd_return_wit_1_split_goal_1 :: "bool" where
  "gcd_return_wit_1_split_goal_1 \<equiv>
    (\<forall> (x::int) (y::int) (retval::int).
      ((retval = (Zgcd y (x % y))) \<longrightarrow>
      (y ~= 0) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (INT_MIN < y) \<longrightarrow>
      (retval = (Zgcd x y))))"

abbreviation gcd_return_wit_2 :: "bool" where
  "gcd_return_wit_2 \<equiv>
    (
(\<forall> (x::int) (y::int) (retval::int).
      ((retval = (Zabs x)) \<longrightarrow>
      (y = 0) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (INT_MIN < y) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(retval = (Zgcd x y))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (x::int) (y::int) (retval::int).
      ((retval = (Zabs x)) \<longrightarrow>
      (y = 0) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (INT_MIN < y) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(retval = (Zgcd x (0::int)))\<rceil>\<^sub>p
  &&  emp)))))"

abbreviation gcd_return_wit_2_split_goal_1 :: "bool" where
  "gcd_return_wit_2_split_goal_1 \<equiv>
    (\<forall> (x::int) (y::int) (retval::int).
      ((retval = (Zabs x)) \<longrightarrow>
      (y = 0) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (INT_MIN < y) \<longrightarrow>
      (retval = (Zgcd x (0::int)))))"

abbreviation gcd_partial_solve_wit_1 :: "bool" where
  "gcd_partial_solve_wit_1 \<equiv>
    (\<forall> (x::int) (y::int).
      ((y = 0) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (INT_MIN < y) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(INT_MIN < x)\<rceil>\<^sub>p &&
  \<lceil>(x <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(y = 0)\<rceil>\<^sub>p &&
  \<lceil>(x <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(y <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(y >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < x)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < y)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation gcd_partial_solve_wit_2_pure :: "bool" where
  "gcd_partial_solve_wit_2_pure \<equiv>
    (
(\<forall> (x::int) (y::int).
      ((y ~= 0) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (INT_MIN < y) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>(INT_MIN < (x % y))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (x::int) (y::int).
      ((x >= INT_MIN) \<longrightarrow>
      (y ~= 0) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (INT_MIN < y) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>(INT_MIN < (x % y))\<rceil>\<^sub>p)))))"

abbreviation gcd_partial_solve_wit_2_pure_split_goal_1 :: "bool" where
  "gcd_partial_solve_wit_2_pure_split_goal_1 \<equiv>
    (\<forall> (x::int) (y::int).
      ((x >= INT_MIN) \<longrightarrow>
      (y ~= 0) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (INT_MIN < y) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''y'') # INT |-> y)) |-- (  \<lceil>(INT_MIN < (x % y))\<rceil>\<^sub>p))))"

abbreviation gcd_partial_solve_wit_2_aux :: "bool" where
  "gcd_partial_solve_wit_2_aux \<equiv>
    (\<forall> (x::int) (y::int).
      ((y ~= 0) \<longrightarrow>
      (x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      (INT_MIN < x) \<longrightarrow>
      (INT_MIN < y) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(INT_MIN < y)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < (x % y))\<rceil>\<^sub>p &&
  \<lceil>(y ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(x <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(y <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(y >= INT_MIN)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < x)\<rceil>\<^sub>p &&
  \<lceil>(INT_MIN < y)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation gcd_partial_solve_wit_2 :: "bool" where
  "gcd_partial_solve_wit_2 \<equiv>
    (gcd_partial_solve_wit_2_pure) \<longrightarrow> (gcd_partial_solve_wit_2_aux)"

ML_val \<open>Printer_External_Syntax.check @{context} ["Zabs", "Zgcd", "INT_MIN", "INT_MAX"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + gcd_goal_Operations 
+
  assumes proof_of_gcd_safety_wit_1: "gcd_safety_wit_1"
  and proof_of_gcd_safety_wit_2: "gcd_safety_wit_2"
  and proof_of_gcd_entail_wit_1: "gcd_entail_wit_1"
  and proof_of_gcd_return_wit_1: "gcd_return_wit_1"
  and proof_of_gcd_return_wit_2: "gcd_return_wit_2"
  and proof_of_gcd_partial_solve_wit_1: "gcd_partial_solve_wit_1"
  and proof_of_gcd_partial_solve_wit_2_pure: "gcd_partial_solve_wit_2_pure"
  and proof_of_gcd_partial_solve_wit_2: "gcd_partial_solve_wit_2"

end
