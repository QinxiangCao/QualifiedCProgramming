theory pos_int_pair_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_pos_int_pair.pos_int_pair_lib" "Strategy_pos_int_pair.pos_int_pair_strategy_goal" "pos_int_pair_c_program"
begin

named_theorems pos_int_pair_goal_vc_proofs "Primary VC proofs"

locale pos_int_pair_goal_Operations = QCP32BE_Operations  + CEnv pos_int_pair_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> pos_int_pair_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("StructPredint_pair", "(pos_int_pair_h_program.StructPredint_pair pos_int_pair_c_program.ProgramCEnv)"), ("UndefStructPredint_pair", "(pos_int_pair_h_program.UndefStructPredint_pair pos_int_pair_c_program.ProgramCEnv)"), ("StructPaddingint_pair", "pos_int_pair_h_program.StructPaddingint_pair"), ("zero_record_int_pair", "pos_int_pair_h_program.zero_record_int_pair"), ("make_record_int_pair", "pos_int_pair_h_program.make_record_int_pair"), ("int_pair_a", "pos_int_pair_h_program.int_pair_a"), ("int_pair_b", "pos_int_pair_h_program.int_pair_b")]\<close>

abbreviation diffx1_safety_wit_1 :: "bool" where
  "diffx1_safety_wit_1 \<equiv>
    (\<forall> (px::int) (py::int) (qx::int) (qy::int) (p::int) (q::int).
      ((qy <= INT_MAX) \<longrightarrow>
      (py <= INT_MAX) \<longrightarrow>
      (qx <= INT_MAX) \<longrightarrow>
      (px <= INT_MAX) \<longrightarrow>
      (qy >= 0) \<longrightarrow>
      (py >= 0) \<longrightarrow>
      (qx >= 0) \<longrightarrow>
      (px >= 0) \<longrightarrow>
      ((  (store_pos_int_pair q qx qy)
  ** (store_pos_int_pair p px py)
  ** ((cenv_variable_address qcp_selected_env ''temp'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''q'') # PTR |-> q)) |-- (  \<lceil>((px - qx) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (px - qx))\<rceil>\<^sub>p))))"

abbreviation diffx1_entail_wit_1 :: "bool" where
  "diffx1_entail_wit_1 \<equiv>
    (\<forall> (px::int) (py::int) (qx::int) (qy::int) (p::int) (q::int).
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''q'') # PTR |-> q)
  ** (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)) |-- (  \<lceil>(qy <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(py <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(qx <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(px <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(qy >= 0)\<rceil>\<^sub>p &&
  \<lceil>(py >= 0)\<rceil>\<^sub>p &&
  \<lceil>(qx >= 0)\<rceil>\<^sub>p &&
  \<lceil>(px >= 0)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''q'') # PTR |-> q)
  ** (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy))))"

abbreviation diffx1_return_wit_1 :: "bool" where
  "diffx1_return_wit_1 \<equiv>
    (\<forall> (px::int) (py::int) (qx::int) (qy::int) (p::int) (q::int).
      ((qy <= INT_MAX) \<longrightarrow>
      (py <= INT_MAX) \<longrightarrow>
      (qx <= INT_MAX) \<longrightarrow>
      (px <= INT_MAX) \<longrightarrow>
      (qy >= 0) \<longrightarrow>
      (py >= 0) \<longrightarrow>
      (qx >= 0) \<longrightarrow>
      (px >= 0) \<longrightarrow>
      ((  (store_pos_int_pair q qx qy)
  ** (store_pos_int_pair p px py)) |-- (  \<lceil>((px - qx) = (px - qx))\<rceil>\<^sub>p
  &&  (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)))))"

abbreviation diffx1_partial_solve_wit_1 :: "bool" where
  "diffx1_partial_solve_wit_1 \<equiv>
    (\<forall> (px::int) (py::int) (qx::int) (qy::int) (p::int) (q::int).
      ((qy <= INT_MAX) \<longrightarrow>
      (py <= INT_MAX) \<longrightarrow>
      (qx <= INT_MAX) \<longrightarrow>
      (px <= INT_MAX) \<longrightarrow>
      (qy >= 0) \<longrightarrow>
      (py >= 0) \<longrightarrow>
      (qx >= 0) \<longrightarrow>
      (px >= 0) \<longrightarrow>
      ((  (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)) |-- (  \<lceil>(qy <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(py <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(qx <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(px <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(qy >= 0)\<rceil>\<^sub>p &&
  \<lceil>(py >= 0)\<rceil>\<^sub>p &&
  \<lceil>(qx >= 0)\<rceil>\<^sub>p &&
  \<lceil>(px >= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> px)
  ** (store_pos_int_pair_y_only p px py)
  ** (store_pos_int_pair q qx qy)))))"

abbreviation diffx1_partial_solve_wit_2 :: "bool" where
  "diffx1_partial_solve_wit_2 \<equiv>
    (\<forall> (px::int) (py::int) (qx::int) (qy::int) (p::int) (q::int).
      ((qy <= INT_MAX) \<longrightarrow>
      (py <= INT_MAX) \<longrightarrow>
      (qx <= INT_MAX) \<longrightarrow>
      (px <= INT_MAX) \<longrightarrow>
      (qy >= 0) \<longrightarrow>
      (py >= 0) \<longrightarrow>
      (qx >= 0) \<longrightarrow>
      (px >= 0) \<longrightarrow>
      ((  (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)) |-- (  \<lceil>(qy <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(py <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(qx <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(px <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(qy >= 0)\<rceil>\<^sub>p &&
  \<lceil>(py >= 0)\<rceil>\<^sub>p &&
  \<lceil>(qx >= 0)\<rceil>\<^sub>p &&
  \<lceil>(px >= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> qx)
  ** (store_pos_int_pair_y_only q qx qy)
  ** (store_pos_int_pair p px py)))))"

abbreviation diffx2_safety_wit_1 :: "bool" where
  "diffx2_safety_wit_1 \<equiv>
    (\<forall> (px::int) (py::int) (qx::int) (qy::int) (p::int) (q::int).
      ((px >= 0) \<longrightarrow>
      (qx >= 0) \<longrightarrow>
      (px <= INT_MAX) \<longrightarrow>
      (qx <= INT_MAX) \<longrightarrow>
      ((  (store_pos_int_pair q qx qy)
  ** (store_pos_int_pair p px py)
  ** ((cenv_variable_address qcp_selected_env ''temp'') # INT |->_)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''q'') # PTR |-> q)) |-- (  \<lceil>((px - qx) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (px - qx))\<rceil>\<^sub>p))))"

abbreviation diffx2_entail_wit_1 :: "bool" where
  "diffx2_entail_wit_1 \<equiv>
    (\<forall> (px::int) (py::int) (qx::int) (qy::int) (p::int) (q::int).
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''q'') # PTR |-> q)
  ** (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)) |-- (  \<lceil>(px >= 0)\<rceil>\<^sub>p &&
  \<lceil>(qx >= 0)\<rceil>\<^sub>p &&
  \<lceil>(px <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(qx <= INT_MAX)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** ((cenv_variable_address qcp_selected_env ''q'') # PTR |-> q)
  ** (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy))))"

abbreviation diffx2_return_wit_1 :: "bool" where
  "diffx2_return_wit_1 \<equiv>
    (\<forall> (px::int) (py::int) (qx::int) (qy::int) (p::int) (q::int).
      ((px >= 0) \<longrightarrow>
      (qx >= 0) \<longrightarrow>
      (px <= INT_MAX) \<longrightarrow>
      (qx <= INT_MAX) \<longrightarrow>
      ((  (store_pos_int_pair q qx qy)
  ** (store_pos_int_pair p px py)) |-- (  \<lceil>((px - qx) = (px - qx))\<rceil>\<^sub>p
  &&  (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)))))"

abbreviation diffx2_partial_solve_wit_1 :: "bool" where
  "diffx2_partial_solve_wit_1 \<equiv>
    (\<forall> (px::int) (py::int) (qx::int) (qy::int) (p::int) (q::int).
      ((px >= 0) \<longrightarrow>
      (qx >= 0) \<longrightarrow>
      (px <= INT_MAX) \<longrightarrow>
      (qx <= INT_MAX) \<longrightarrow>
      ((  (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)) |-- (  \<lceil>(px >= 0)\<rceil>\<^sub>p &&
  \<lceil>(qx >= 0)\<rceil>\<^sub>p &&
  \<lceil>(px <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(qx <= INT_MAX)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> px)
  ** (store_pos_int_pair_y_only p px py)
  ** (store_pos_int_pair q qx qy)))))"

abbreviation diffx2_partial_solve_wit_2 :: "bool" where
  "diffx2_partial_solve_wit_2 \<equiv>
    (\<forall> (px::int) (py::int) (qx::int) (qy::int) (p::int) (q::int).
      ((px >= 0) \<longrightarrow>
      (qx >= 0) \<longrightarrow>
      (px <= INT_MAX) \<longrightarrow>
      (qx <= INT_MAX) \<longrightarrow>
      ((  (store_pos_int_pair p px py)
  ** (store_pos_int_pair q qx qy)) |-- (  \<lceil>(px >= 0)\<rceil>\<^sub>p &&
  \<lceil>(qx >= 0)\<rceil>\<^sub>p &&
  \<lceil>(px <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>(qx <= INT_MAX)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (q) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> qx)
  ** (store_pos_int_pair_y_only q qx qy)
  ** (store_pos_int_pair p px py)))))"

abbreviation getx_return_wit_1 :: "bool" where
  "getx_return_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (store_pos_int_pair p x y)) |-- (  \<lceil>(x >= 0)\<rceil>\<^sub>p
  &&  (store_pos_int_pair p x y))))"

abbreviation getx_partial_solve_wit_1 :: "bool" where
  "getx_partial_solve_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (store_pos_int_pair p x y)) |-- (  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> x)
  ** (store_pos_int_pair_y_only p x y))))"

abbreviation slow_sub_safety_wit_1 :: "bool" where
  "slow_sub_safety_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p x0 y0)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)) |-- (  \<lceil>(0 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 0)\<rceil>\<^sub>p))))"

abbreviation slow_sub_safety_wit_2 :: "bool" where
  "slow_sub_safety_wit_2 \<equiv>
    (
(\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 ~= 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p x0 y0)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)) |-- (  \<lceil>((x0 - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (x0 - 1))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 ~= 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p x0 y0)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)) |-- (  \<lceil>((x0 - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (x0 - 1))\<rceil>\<^sub>p)))))"

abbreviation slow_sub_safety_wit_2_split_goal_1 :: "bool" where
  "slow_sub_safety_wit_2_split_goal_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 ~= 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p x0 y0)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)) |-- (  \<lceil>((x0 - 1) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation slow_sub_safety_wit_2_split_goal_2 :: "bool" where
  "slow_sub_safety_wit_2_split_goal_2 \<equiv>
    (\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 ~= 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p x0 y0)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)) |-- (  \<lceil>((INT_MIN) <= (x0 - 1))\<rceil>\<^sub>p))))"

abbreviation slow_sub_safety_wit_3 :: "bool" where
  "slow_sub_safety_wit_3 \<equiv>
    (\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 ~= 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p x0 y0)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation slow_sub_safety_wit_4 :: "bool" where
  "slow_sub_safety_wit_4 \<equiv>
    (
(\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 ~= 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p (x0 - 1) y0)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)) |-- (  \<lceil>((y0 - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (y0 - 1))\<rceil>\<^sub>p))))) \<or>
(
(\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 ~= 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p (x0 - 1) y0)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)) |-- (  \<lceil>((y0 - 1) <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= (y0 - 1))\<rceil>\<^sub>p)))))"

abbreviation slow_sub_safety_wit_4_split_goal_1 :: "bool" where
  "slow_sub_safety_wit_4_split_goal_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 ~= 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p (x0 - 1) y0)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)) |-- (  \<lceil>((y0 - 1) <= INT_MAX)\<rceil>\<^sub>p))))"

abbreviation slow_sub_safety_wit_4_split_goal_2 :: "bool" where
  "slow_sub_safety_wit_4_split_goal_2 \<equiv>
    (\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 ~= 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p (x0 - 1) y0)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)) |-- (  \<lceil>((INT_MIN) <= (y0 - 1))\<rceil>\<^sub>p))))"

abbreviation slow_sub_safety_wit_5 :: "bool" where
  "slow_sub_safety_wit_5 \<equiv>
    (\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 ~= 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p (x0 - 1) y0)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)) |-- (  \<lceil>(1 <= INT_MAX)\<rceil>\<^sub>p &&
  \<lceil>((INT_MIN) <= 1)\<rceil>\<^sub>p))))"

abbreviation slow_sub_entail_wit_1 :: "bool" where
  "slow_sub_entail_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((x >= y) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** (store_pos_int_pair p x y)) |-- (  EX x0::int. EX y0::int.
  \<lceil>(x >= y)\<rceil>\<^sub>p &&
  \<lceil>(x0 >= 0)\<rceil>\<^sub>p &&
  \<lceil>(y0 >= 0)\<rceil>\<^sub>p &&
  \<lceil>((x - x0) = (y - y0))\<rceil>\<^sub>p &&
  \<lceil>(x >= x0)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** (store_pos_int_pair p x0 y0)))))"

abbreviation slow_sub_entail_wit_2 :: "bool" where
  "slow_sub_entail_wit_2 \<equiv>
    (\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 ~= 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p (x0 - 1) (y0 - 1))
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)) |-- (  EX x0_2::int. EX y0_2::int.
  \<lceil>(x >= y)\<rceil>\<^sub>p &&
  \<lceil>(x0_2 >= 0)\<rceil>\<^sub>p &&
  \<lceil>(y0_2 >= 0)\<rceil>\<^sub>p &&
  \<lceil>((x - x0_2) = (y - y0_2))\<rceil>\<^sub>p &&
  \<lceil>(x >= x0_2)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** (store_pos_int_pair p x0_2 y0_2)))))"

abbreviation slow_sub_return_wit_1 :: "bool" where
  "slow_sub_return_wit_1 \<equiv>
    (
(\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 = 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p x0 y0)) |-- (  (store_pos_int_pair p (x - y) (0::int))))))) \<or>
(
(\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 = 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p x0 y0)) |-- (  (store_pos_int_pair p (x - y) (0::int)))))))"

abbreviation slow_sub_return_wit_1_split_goal_spatial :: "bool" where
  "slow_sub_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 = 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p x0 y0)) |-- (  (store_pos_int_pair p (x - y) (0::int))))))"

abbreviation slow_sub_partial_solve_wit_1 :: "bool" where
  "slow_sub_partial_solve_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p x0 y0)) |-- (  \<lceil>(x >= y)\<rceil>\<^sub>p &&
  \<lceil>(x0 >= 0)\<rceil>\<^sub>p &&
  \<lceil>(y0 >= 0)\<rceil>\<^sub>p &&
  \<lceil>((x - x0) = (y - y0))\<rceil>\<^sub>p &&
  \<lceil>(x >= x0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''b'') # INT |-> y0)
  ** (store_pos_int_pair_x_only p x0 y0)))))"

abbreviation slow_sub_partial_solve_wit_2 :: "bool" where
  "slow_sub_partial_solve_wit_2 \<equiv>
    (\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 ~= 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p x0 y0)) |-- (  \<lceil>(y0 ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(x >= y)\<rceil>\<^sub>p &&
  \<lceil>(x0 >= 0)\<rceil>\<^sub>p &&
  \<lceil>(y0 >= 0)\<rceil>\<^sub>p &&
  \<lceil>((x - x0) = (y - y0))\<rceil>\<^sub>p &&
  \<lceil>(x >= x0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> x0)
  ** (store_pos_int_pair_y_only p x0 y0)))))"

abbreviation slow_sub_partial_solve_wit_3 :: "bool" where
  "slow_sub_partial_solve_wit_3 \<equiv>
    (\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 ~= 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p x0 y0)) |-- (  \<lceil>(y0 ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(x >= y)\<rceil>\<^sub>p &&
  \<lceil>(x0 >= 0)\<rceil>\<^sub>p &&
  \<lceil>(y0 >= 0)\<rceil>\<^sub>p &&
  \<lceil>((x - x0) = (y - y0))\<rceil>\<^sub>p &&
  \<lceil>(x >= x0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |->_)
  ** (store_pos_int_pair_y_only p x0 y0)))))"

abbreviation slow_sub_partial_solve_wit_4 :: "bool" where
  "slow_sub_partial_solve_wit_4 \<equiv>
    (\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 ~= 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p (x0 - 1) y0)) |-- (  \<lceil>(y0 ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(x >= y)\<rceil>\<^sub>p &&
  \<lceil>(x0 >= 0)\<rceil>\<^sub>p &&
  \<lceil>(y0 >= 0)\<rceil>\<^sub>p &&
  \<lceil>((x - x0) = (y - y0))\<rceil>\<^sub>p &&
  \<lceil>(x >= x0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''b'') # INT |-> y0)
  ** (store_pos_int_pair_x_only p (x0 - 1) y0)))))"

abbreviation slow_sub_partial_solve_wit_5 :: "bool" where
  "slow_sub_partial_solve_wit_5 \<equiv>
    (\<forall> (x::int) (y::int) (p::int) (x0::int) (y0::int).
      ((y0 ~= 0) \<longrightarrow>
      (x >= y) \<longrightarrow>
      (x0 >= 0) \<longrightarrow>
      (y0 >= 0) \<longrightarrow>
      ((x - x0) = (y - y0)) \<longrightarrow>
      (x >= x0) \<longrightarrow>
      ((  (store_pos_int_pair p (x0 - 1) y0)) |-- (  \<lceil>(y0 ~= 0)\<rceil>\<^sub>p &&
  \<lceil>(x >= y)\<rceil>\<^sub>p &&
  \<lceil>(x0 >= 0)\<rceil>\<^sub>p &&
  \<lceil>(y0 >= 0)\<rceil>\<^sub>p &&
  \<lceil>((x - x0) = (y - y0))\<rceil>\<^sub>p &&
  \<lceil>(x >= x0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''b'') # INT |->_)
  ** (store_pos_int_pair_x_only p (x0 - 1) y0)))))"

abbreviation swap_entail_wit_1 :: "bool" where
  "swap_entail_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** (store_pos_int_pair p x y)) |-- (  \<lceil>(y >= 0)\<rceil>\<^sub>p &&
  \<lceil>(x >= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''b'') # INT |-> y)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p))))"

abbreviation swap_entail_wit_2 :: "bool" where
  "swap_entail_wit_2 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((y >= 0) \<longrightarrow>
      (x >= 0) \<longrightarrow>
      ((  ((cenv_variable_address qcp_selected_env ''temp'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''b'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> y)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)) |-- (  \<lceil>(y >= 0)\<rceil>\<^sub>p &&
  \<lceil>(x >= 0)\<rceil>\<^sub>p
  &&  (store_pos_int_pair p y x)
  ** ((cenv_variable_address qcp_selected_env ''temp'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)))))"

abbreviation swap_return_wit_1 :: "bool" where
  "swap_return_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((y >= 0) \<longrightarrow>
      (x >= 0) \<longrightarrow>
      ((  (store_pos_int_pair p y x)) |-- (  (store_pos_int_pair p y x)))))"

abbreviation swap2_entail_wit_1 :: "bool" where
  "swap2_entail_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** (store_pos_int_pair p x y)) |-- (  \<lceil>(x >= 0)\<rceil>\<^sub>p &&
  \<lceil>(y >= 0)\<rceil>\<^sub>p
  &&  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** (store_pos_int_pair p x y))))"

abbreviation swap2_return_wit_1 :: "bool" where
  "swap2_return_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((x >= 0) \<longrightarrow>
      (y >= 0) \<longrightarrow>
      ((  (store_pos_int_pair p y x)) |-- (  (store_pos_int_pair p y x)))))"

abbreviation swap2_partial_solve_wit_1 :: "bool" where
  "swap2_partial_solve_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((x >= 0) \<longrightarrow>
      (y >= 0) \<longrightarrow>
      ((  (store_pos_int_pair p x y)) |-- (  \<lceil>(x >= 0)\<rceil>\<^sub>p &&
  \<lceil>(y >= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> x)
  ** (store_pos_int_pair_y_only p x y)))))"

abbreviation swap2_partial_solve_wit_2 :: "bool" where
  "swap2_partial_solve_wit_2 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((x >= 0) \<longrightarrow>
      (y >= 0) \<longrightarrow>
      ((  (store_pos_int_pair p x y)) |-- (  \<lceil>(x >= 0)\<rceil>\<^sub>p &&
  \<lceil>(y >= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''b'') # INT |-> y)
  ** (store_pos_int_pair_x_only p x y)))))"

abbreviation swap2_partial_solve_wit_3 :: "bool" where
  "swap2_partial_solve_wit_3 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((x >= 0) \<longrightarrow>
      (y >= 0) \<longrightarrow>
      ((  (store_pos_int_pair p x y)) |-- (  \<lceil>(x >= 0)\<rceil>\<^sub>p &&
  \<lceil>(y >= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |->_)
  ** (store_pos_int_pair_y_only p x y)))))"

abbreviation swap2_partial_solve_wit_4 :: "bool" where
  "swap2_partial_solve_wit_4 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((x >= 0) \<longrightarrow>
      (y >= 0) \<longrightarrow>
      ((  (store_pos_int_pair p y y)) |-- (  \<lceil>(x >= 0)\<rceil>\<^sub>p &&
  \<lceil>(y >= 0)\<rceil>\<^sub>p
  &&  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''b'') # INT |->_)
  ** (store_pos_int_pair_x_only p y y)))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MAX", "store_pos_int_pair_x_only", "store_pos_int_pair_y_only", "store_pos_int_pair"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + pos_int_pair_goal_Operations  + qcp_strategy_1: pos_int_pair_strategy_goal.pos_int_pair_Strategy_Correct 
+
  assumes proof_of_diffx1_safety_wit_1: "diffx1_safety_wit_1"
  and proof_of_diffx1_entail_wit_1: "diffx1_entail_wit_1"
  and proof_of_diffx1_return_wit_1: "diffx1_return_wit_1"
  and proof_of_diffx1_partial_solve_wit_1: "diffx1_partial_solve_wit_1"
  and proof_of_diffx1_partial_solve_wit_2: "diffx1_partial_solve_wit_2"
  and proof_of_diffx2_safety_wit_1: "diffx2_safety_wit_1"
  and proof_of_diffx2_entail_wit_1: "diffx2_entail_wit_1"
  and proof_of_diffx2_return_wit_1: "diffx2_return_wit_1"
  and proof_of_diffx2_partial_solve_wit_1: "diffx2_partial_solve_wit_1"
  and proof_of_diffx2_partial_solve_wit_2: "diffx2_partial_solve_wit_2"
  and proof_of_getx_return_wit_1: "getx_return_wit_1"
  and proof_of_getx_partial_solve_wit_1: "getx_partial_solve_wit_1"
  and proof_of_slow_sub_safety_wit_1: "slow_sub_safety_wit_1"
  and proof_of_slow_sub_safety_wit_2: "slow_sub_safety_wit_2"
  and proof_of_slow_sub_safety_wit_3: "slow_sub_safety_wit_3"
  and proof_of_slow_sub_safety_wit_4: "slow_sub_safety_wit_4"
  and proof_of_slow_sub_safety_wit_5: "slow_sub_safety_wit_5"
  and proof_of_slow_sub_entail_wit_1: "slow_sub_entail_wit_1"
  and proof_of_slow_sub_entail_wit_2: "slow_sub_entail_wit_2"
  and proof_of_slow_sub_return_wit_1: "slow_sub_return_wit_1"
  and proof_of_slow_sub_partial_solve_wit_1: "slow_sub_partial_solve_wit_1"
  and proof_of_slow_sub_partial_solve_wit_2: "slow_sub_partial_solve_wit_2"
  and proof_of_slow_sub_partial_solve_wit_3: "slow_sub_partial_solve_wit_3"
  and proof_of_slow_sub_partial_solve_wit_4: "slow_sub_partial_solve_wit_4"
  and proof_of_slow_sub_partial_solve_wit_5: "slow_sub_partial_solve_wit_5"
  and proof_of_swap_entail_wit_1: "swap_entail_wit_1"
  and proof_of_swap_entail_wit_2: "swap_entail_wit_2"
  and proof_of_swap_return_wit_1: "swap_return_wit_1"
  and proof_of_swap2_entail_wit_1: "swap2_entail_wit_1"
  and proof_of_swap2_return_wit_1: "swap2_return_wit_1"
  and proof_of_swap2_partial_solve_wit_1: "swap2_partial_solve_wit_1"
  and proof_of_swap2_partial_solve_wit_2: "swap2_partial_solve_wit_2"
  and proof_of_swap2_partial_solve_wit_3: "swap2_partial_solve_wit_3"
  and proof_of_swap2_partial_solve_wit_4: "swap2_partial_solve_wit_4"

end
