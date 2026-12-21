theory given_mark_strong_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

named_theorems given_mark_strong_goal_vc_proofs "Primary VC proofs"

locale given_mark_strong_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation bounded_power_of_two_safety_wit_1 :: "bool" where
  "bounded_power_of_two_safety_wit_1 \<equiv>
    ((  TT && emp ) |-- (  \<lceil>(32 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 32)\<rceil>\<^sub>p))"

abbreviation bounded_power_of_two_return_wit_1 :: "bool" where
  "bounded_power_of_two_return_wit_1 \<equiv>
    (
((  TT && emp ) |-- (  EX t::int.
  \<lceil>(0 < t)\<rceil>\<^sub>p &&
  \<lceil>(t < 10)\<rceil>\<^sub>p &&
  \<lceil>(32 = (qcp_shiftl 1 (t + 2)))\<rceil>\<^sub>p
  &&  emp))) \<or>
(
((  TT && emp ) |-- (  EX t::int.
  \<lceil>(0 < t)\<rceil>\<^sub>p &&
  \<lceil>(t < 10)\<rceil>\<^sub>p &&
  \<lceil>(32 = (qcp_shiftl 1 (t + 2)))\<rceil>\<^sub>p
  &&  emp)))"

abbreviation given_of_marked_call_entail_wit_1 :: "bool" where
  "given_of_marked_call_entail_wit_1 \<equiv>
    (\<forall> (t::int) (retval::int).
      ((0 < t) \<longrightarrow>
      (t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (t + 2))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> retval)) |-- (  \<lceil>((qcp_shiftl 1 (t + 2)) = (qcp_shiftl 1 (t + 2)))\<rceil>\<^sub>p &&
  \<lceil>(0 < t)\<rceil>\<^sub>p &&
  \<lceil>(t < 10)\<rceil>\<^sub>p &&
  \<lceil>(retval = (qcp_shiftl 1 (t + 2)))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''x'') # INT |-> (qcp_shiftl 1 (t + 2)))))))"

abbreviation given_of_marked_call_entail_wit_2 :: "bool" where
  "given_of_marked_call_entail_wit_2 \<equiv>
    (\<forall> (t::int) (retval::int).
      (((qcp_shiftl 1 (t + 2)) = (qcp_shiftl 1 (t + 2))) \<longrightarrow>
      (0 < t) \<longrightarrow>
      (t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (t + 2))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX u::int.
  \<lceil>((qcp_shiftl 1 (t + 2)) = (qcp_shiftl 1 u))\<rceil>\<^sub>p &&
  \<lceil>(u >= 2)\<rceil>\<^sub>p &&
  \<lceil>(0 < t)\<rceil>\<^sub>p &&
  \<lceil>(t < 10)\<rceil>\<^sub>p &&
  \<lceil>(retval = (qcp_shiftl 1 (t + 2)))\<rceil>\<^sub>p
  &&  emp))))"

abbreviation given_of_marked_call_return_wit_1 :: "bool" where
  "given_of_marked_call_return_wit_1 \<equiv>
    (\<forall> (t::int) (retval::int) (u::int).
      (((qcp_shiftl 1 (t + 2)) = (qcp_shiftl 1 u)) \<longrightarrow>
      (u >= 2) \<longrightarrow>
      (0 < t) \<longrightarrow>
      (t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (t + 2))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX u_2::int.
  \<lceil>((qcp_shiftl 1 (t + 2)) = (qcp_shiftl 1 u_2))\<rceil>\<^sub>p &&
  \<lceil>(u_2 >= 2)\<rceil>\<^sub>p
  &&  emp))))"

abbreviation given_of_marked_call_partial_solve_wit_1 :: "bool" where
  "given_of_marked_call_partial_solve_wit_1 \<equiv>
    ((  TT && emp ) |-- (  TT && emp ))"

abbreviation given_from_of_two_marked_calls_safety_wit_1 :: "bool" where
  "given_from_of_two_marked_calls_safety_wit_1 \<equiv>
    (
(\<forall> (first_t::int) (second_t::int) (retval::int) (retval_2::int).
      (((qcp_shiftl 1 (second_t + 2)) = (qcp_shiftl 1 (second_t + 2))) \<longrightarrow>
      (0 < second_t) \<longrightarrow>
      (second_t < 10) \<longrightarrow>
      (retval_2 = (qcp_shiftl 1 (second_t + 2))) \<longrightarrow>
      (0 < first_t) \<longrightarrow>
      (first_t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (first_t + 2))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''second'') # INT |-> (qcp_shiftl 1 (second_t + 2)))
  ** ((cenv_variable_address qcp_selected_env ''first'') # INT |-> (qcp_shiftl 1 (first_t + 2)))) |-- (  \<lceil>(((qcp_shiftl 1 (first_t + 2)) + (qcp_shiftl 1 (second_t + 2))) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((qcp_shiftl 1 (first_t + 2)) + (qcp_shiftl 1 (second_t + 2))))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (first_t::int) (second_t::int) (retval::int) (retval_2::int).
      (((qcp_shiftl 1 (second_t + 2)) = (qcp_shiftl 1 (second_t + 2))) \<longrightarrow>
      (0 < second_t) \<longrightarrow>
      (second_t < 10) \<longrightarrow>
      (retval_2 = (qcp_shiftl 1 (second_t + 2))) \<longrightarrow>
      (0 < first_t) \<longrightarrow>
      (first_t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (first_t + 2))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''second'') # INT |-> (qcp_shiftl 1 (second_t + 2)))
  ** ((cenv_variable_address qcp_selected_env ''first'') # INT |-> (qcp_shiftl 1 (first_t + 2)))) |-- (  \<lceil>(((qcp_shiftl 1 (first_t + 2)) + (qcp_shiftl 1 (second_t + 2))) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= ((qcp_shiftl 1 (first_t + 2)) + (qcp_shiftl 1 (second_t + 2))))\<rceil>\<^sub>p)))))"

abbreviation given_from_of_two_marked_calls_safety_wit_1_split_goal_1 :: "bool" where
  "given_from_of_two_marked_calls_safety_wit_1_split_goal_1 \<equiv>
    (\<forall> (first_t::int) (second_t::int) (retval::int) (retval_2::int).
      (((qcp_shiftl 1 (second_t + 2)) = (qcp_shiftl 1 (second_t + 2))) \<longrightarrow>
      (0 < second_t) \<longrightarrow>
      (second_t < 10) \<longrightarrow>
      (retval_2 = (qcp_shiftl 1 (second_t + 2))) \<longrightarrow>
      (0 < first_t) \<longrightarrow>
      (first_t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (first_t + 2))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''second'') # INT |-> (qcp_shiftl 1 (second_t + 2)))
  ** ((cenv_variable_address qcp_selected_env ''first'') # INT |-> (qcp_shiftl 1 (first_t + 2)))) |-- (  \<lceil>(((qcp_shiftl 1 (first_t + 2)) + (qcp_shiftl 1 (second_t + 2))) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation given_from_of_two_marked_calls_safety_wit_1_split_goal_2 :: "bool" where
  "given_from_of_two_marked_calls_safety_wit_1_split_goal_2 \<equiv>
    (\<forall> (first_t::int) (second_t::int) (retval::int) (retval_2::int).
      (((qcp_shiftl 1 (second_t + 2)) = (qcp_shiftl 1 (second_t + 2))) \<longrightarrow>
      (0 < second_t) \<longrightarrow>
      (second_t < 10) \<longrightarrow>
      (retval_2 = (qcp_shiftl 1 (second_t + 2))) \<longrightarrow>
      (0 < first_t) \<longrightarrow>
      (first_t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (first_t + 2))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''second'') # INT |-> (qcp_shiftl 1 (second_t + 2)))
  ** ((cenv_variable_address qcp_selected_env ''first'') # INT |-> (qcp_shiftl 1 (first_t + 2)))) |-- (  \<lceil>((INT_MIN) <= ((qcp_shiftl 1 (first_t + 2)) + (qcp_shiftl 1 (second_t + 2))))\<rceil>\<^sub>p))))"

abbreviation given_from_of_two_marked_calls_entail_wit_1 :: "bool" where
  "given_from_of_two_marked_calls_entail_wit_1 \<equiv>
    (\<forall> (first_t::int) (second_t::int) (retval::int) (retval_2::int).
      ((0 < second_t) \<longrightarrow>
      (second_t < 10) \<longrightarrow>
      (retval_2 = (qcp_shiftl 1 (second_t + 2))) \<longrightarrow>
      (0 < first_t) \<longrightarrow>
      (first_t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (first_t + 2))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''first'') # INT |-> retval)) |-- (  \<lceil>((qcp_shiftl 1 (first_t + 2)) = (qcp_shiftl 1 (first_t + 2)))\<rceil>\<^sub>p &&
  \<lceil>(0 < second_t)\<rceil>\<^sub>p &&
  \<lceil>(second_t < 10)\<rceil>\<^sub>p &&
  \<lceil>(retval_2 = (qcp_shiftl 1 (second_t + 2)))\<rceil>\<^sub>p &&
  \<lceil>(0 < first_t)\<rceil>\<^sub>p &&
  \<lceil>(first_t < 10)\<rceil>\<^sub>p &&
  \<lceil>(retval = (qcp_shiftl 1 (first_t + 2)))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''first'') # INT |-> (qcp_shiftl 1 (first_t + 2)))))))"

abbreviation given_from_of_two_marked_calls_entail_wit_2 :: "bool" where
  "given_from_of_two_marked_calls_entail_wit_2 \<equiv>
    (\<forall> (first_t::int) (second_t::int) (retval::int) (retval_2::int).
      (((qcp_shiftl 1 (first_t + 2)) = (qcp_shiftl 1 (first_t + 2))) \<longrightarrow>
      (0 < second_t) \<longrightarrow>
      (second_t < 10) \<longrightarrow>
      (retval_2 = (qcp_shiftl 1 (second_t + 2))) \<longrightarrow>
      (0 < first_t) \<longrightarrow>
      (first_t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (first_t + 2))) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''second'') # INT |-> retval_2)) |-- (  \<lceil>((qcp_shiftl 1 (second_t + 2)) = (qcp_shiftl 1 (second_t + 2)))\<rceil>\<^sub>p &&
  \<lceil>(0 < second_t)\<rceil>\<^sub>p &&
  \<lceil>(second_t < 10)\<rceil>\<^sub>p &&
  \<lceil>(retval_2 = (qcp_shiftl 1 (second_t + 2)))\<rceil>\<^sub>p &&
  \<lceil>(0 < first_t)\<rceil>\<^sub>p &&
  \<lceil>(first_t < 10)\<rceil>\<^sub>p &&
  \<lceil>(retval = (qcp_shiftl 1 (first_t + 2)))\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''second'') # INT |-> (qcp_shiftl 1 (second_t + 2)))))))"

abbreviation given_from_of_two_marked_calls_return_wit_1 :: "bool" where
  "given_from_of_two_marked_calls_return_wit_1 \<equiv>
    (\<forall> (first_t::int) (second_t::int) (retval::int) (retval_2::int).
      (((qcp_shiftl 1 (second_t + 2)) = (qcp_shiftl 1 (second_t + 2))) \<longrightarrow>
      (0 < second_t) \<longrightarrow>
      (second_t < 10) \<longrightarrow>
      (retval_2 = (qcp_shiftl 1 (second_t + 2))) \<longrightarrow>
      (0 < first_t) \<longrightarrow>
      (first_t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (first_t + 2))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX first_u::int. EX second_u::int.
  \<lceil>(first_u >= 2)\<rceil>\<^sub>p &&
  \<lceil>(second_u >= 2)\<rceil>\<^sub>p &&
  \<lceil>(((qcp_shiftl 1 (first_t + 2)) + (qcp_shiftl 1 (second_t + 2))) = ((qcp_shiftl 1 first_u) + (qcp_shiftl 1 second_u)))\<rceil>\<^sub>p
  &&  emp))))"

abbreviation given_from_of_two_marked_calls_partial_solve_wit_1 :: "bool" where
  "given_from_of_two_marked_calls_partial_solve_wit_1 \<equiv>
    ((  TT && emp ) |-- (  TT && emp ))"

abbreviation given_from_of_two_marked_calls_partial_solve_wit_2 :: "bool" where
  "given_from_of_two_marked_calls_partial_solve_wit_2 \<equiv>
    (\<forall> (first_t::int) (retval::int).
      ((0 < first_t) \<longrightarrow>
      (first_t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (first_t + 2))) \<longrightarrow>
      ((  TT && emp ) |-- (  \<lceil>(0 < first_t)\<rceil>\<^sub>p &&
  \<lceil>(first_t < 10)\<rceil>\<^sub>p &&
  \<lceil>(retval = (qcp_shiftl 1 (first_t + 2)))\<rceil>\<^sub>p
  &&  emp))))"

ML_val \<open>Printer_External_Syntax.check @{context} []\<close>

end

locale VC_Correct = QCP32BE_Rules  + given_mark_strong_goal_Operations 
+
  assumes proof_of_bounded_power_of_two_safety_wit_1: "bounded_power_of_two_safety_wit_1"
  and proof_of_bounded_power_of_two_return_wit_1: "bounded_power_of_two_return_wit_1"
  and proof_of_given_of_marked_call_entail_wit_1: "given_of_marked_call_entail_wit_1"
  and proof_of_given_of_marked_call_entail_wit_2: "given_of_marked_call_entail_wit_2"
  and proof_of_given_of_marked_call_return_wit_1: "given_of_marked_call_return_wit_1"
  and proof_of_given_of_marked_call_partial_solve_wit_1: "given_of_marked_call_partial_solve_wit_1"
  and proof_of_given_from_of_two_marked_calls_safety_wit_1: "given_from_of_two_marked_calls_safety_wit_1"
  and proof_of_given_from_of_two_marked_calls_entail_wit_1: "given_from_of_two_marked_calls_entail_wit_1"
  and proof_of_given_from_of_two_marked_calls_entail_wit_2: "given_from_of_two_marked_calls_entail_wit_2"
  and proof_of_given_from_of_two_marked_calls_return_wit_1: "given_from_of_two_marked_calls_return_wit_1"
  and proof_of_given_from_of_two_marked_calls_partial_solve_wit_1: "given_from_of_two_marked_calls_partial_solve_wit_1"
  and proof_of_given_from_of_two_marked_calls_partial_solve_wit_2: "given_from_of_two_marked_calls_partial_solve_wit_2"

end
