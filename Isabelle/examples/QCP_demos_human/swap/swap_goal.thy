theory swap_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude"
begin

named_theorems swap_goal_vc_proofs "Primary VC proofs"

locale swap_goal_Operations = QCP32BE_Operations  + CEnv SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> SimpleCSeparationLogic.naive_C_Rules32.CEnvInstance"

abbreviation swap_return_wit_1_eq :: "bool" where
  "swap_return_wit_1_eq \<equiv>
    (\<forall> (x::int) (px::int) (py::int).
      ((px = py) \<longrightarrow>
      ((  (py # INT |-> x)) |-- (  (px # INT |-> x)))))"

abbreviation swap_return_wit_2_neq :: "bool" where
  "swap_return_wit_2_neq \<equiv>
    (\<forall> (x::int) (y::int) (px::int) (py::int).
      ((  (px # INT |-> y)
  ** (py # INT |-> x)) |-- (  (px # INT |-> y)
  ** (py # INT |-> x))))"

abbreviation swap_partial_solve_wit_1_eq :: "bool" where
  "swap_partial_solve_wit_1_eq \<equiv>
    (\<forall> (x::int) (px::int) (py::int).
      ((px = py) \<longrightarrow>
      ((  (px # INT |-> x)) |-- (  \<lceil>(px = py)\<rceil>\<^sub>p
  &&  (py # INT |-> x)))))"

abbreviation swap_partial_solve_wit_2_eq :: "bool" where
  "swap_partial_solve_wit_2_eq \<equiv>
    (\<forall> (x::int) (px::int) (py::int).
      ((px = py) \<longrightarrow>
      ((  (py # INT |-> x)) |-- (  \<lceil>(px = py)\<rceil>\<^sub>p
  &&  (px # INT |->_)))))"

abbreviation swap_partial_solve_wit_3_eq :: "bool" where
  "swap_partial_solve_wit_3_eq \<equiv>
    (\<forall> (x::int) (px::int) (py::int).
      ((px = py) \<longrightarrow>
      ((  (px # INT |-> x)) |-- (  \<lceil>(px = py)\<rceil>\<^sub>p
  &&  (py # INT |->_)))))"

abbreviation swap_test1_return_wit_1 :: "bool" where
  "swap_test1_return_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (x_v::int) (y_v::int).
      ((x ~= y) \<longrightarrow>
      (x_v = 1) \<longrightarrow>
      (y_v = 2) \<longrightarrow>
      ((  (x # INT |-> y_v)
  ** (y # INT |-> x_v)) |-- (  EX y_v_2::int. EX x_v_2::int.
  \<lceil>(y_v_2 = 1)\<rceil>\<^sub>p &&
  \<lceil>(x_v_2 = 2)\<rceil>\<^sub>p
  &&  (y # INT |-> y_v_2)
  ** (x # INT |-> x_v_2)))))"

abbreviation swap_test1_partial_solve_wit_1 :: "bool" where
  "swap_test1_partial_solve_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (x_v::int) (y_v::int).
      ((x ~= y) \<longrightarrow>
      (x_v = 1) \<longrightarrow>
      (y_v = 2) \<longrightarrow>
      ((  (x # INT |-> x_v)
  ** (y # INT |-> y_v)) |-- (  \<lceil>(x ~= y)\<rceil>\<^sub>p &&
  \<lceil>(x_v = 1)\<rceil>\<^sub>p &&
  \<lceil>(y_v = 2)\<rceil>\<^sub>p
  &&  (x # INT |-> x_v)
  ** (y # INT |-> y_v)))))"

abbreviation swap_test2_return_wit_1 :: "bool" where
  "swap_test2_return_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (x_v::int).
      ((x = y) \<longrightarrow>
      (x_v = 1) \<longrightarrow>
      ((  (x # INT |-> x_v)) |-- (  EX y_v::int.
  \<lceil>(y_v = 1)\<rceil>\<^sub>p
  &&  (y # INT |-> y_v)))))"

abbreviation swap_test2_partial_solve_wit_1 :: "bool" where
  "swap_test2_partial_solve_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (x_v::int).
      ((x = y) \<longrightarrow>
      (x_v = 1) \<longrightarrow>
      ((  (x # INT |-> x_v)) |-- (  \<lceil>(x = y)\<rceil>\<^sub>p &&
  \<lceil>(x = y)\<rceil>\<^sub>p &&
  \<lceil>(x_v = 1)\<rceil>\<^sub>p
  &&  (x # INT |-> x_v)))))"

ML_val \<open>Printer_External_Syntax.check @{context} []\<close>

end

locale VC_Correct = QCP32BE_Rules  + swap_goal_Operations 
+
  assumes proof_of_swap_return_wit_1_eq: "swap_return_wit_1_eq"
  and proof_of_swap_return_wit_2_neq: "swap_return_wit_2_neq"
  and proof_of_swap_partial_solve_wit_1_eq: "swap_partial_solve_wit_1_eq"
  and proof_of_swap_partial_solve_wit_2_eq: "swap_partial_solve_wit_2_eq"
  and proof_of_swap_partial_solve_wit_3_eq: "swap_partial_solve_wit_3_eq"
  and proof_of_swap_test1_return_wit_1: "swap_test1_return_wit_1"
  and proof_of_swap_test1_partial_solve_wit_1: "swap_test1_partial_solve_wit_1"
  and proof_of_swap_test2_return_wit_1: "swap_test2_return_wit_1"
  and proof_of_swap_test2_partial_solve_wit_1: "swap_test2_partial_solve_wit_1"

end
