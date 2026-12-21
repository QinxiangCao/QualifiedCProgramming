theory swap_simple5_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_swap_simple5.swap_simple5_lib" "Strategy_swap_simple5.swap_simple5_strategy_goal" "swap_simple5_c_program"
begin

named_theorems swap_simple5_goal_vc_proofs "Primary VC proofs"

locale swap_simple5_goal_Operations = QCP32BE_Operations  + CEnv swap_simple5_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> swap_simple5_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("StructPredint_pair", "(swap_simple5_h_program.StructPredint_pair swap_simple5_c_program.ProgramCEnv)"), ("UndefStructPredint_pair", "(swap_simple5_h_program.UndefStructPredint_pair swap_simple5_c_program.ProgramCEnv)"), ("StructPaddingint_pair", "swap_simple5_h_program.StructPaddingint_pair"), ("zero_record_int_pair", "swap_simple5_h_program.zero_record_int_pair"), ("make_record_int_pair", "swap_simple5_h_program.make_record_int_pair"), ("int_pair_a", "swap_simple5_h_program.int_pair_a"), ("int_pair_b", "swap_simple5_h_program.int_pair_b")]\<close>

abbreviation swap_int_pair_entail_wit_1 :: "bool" where
  "swap_int_pair_entail_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)
  ** (store_int_pair p x y)) |-- (  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''b'') # INT |-> y)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p))))"

abbreviation swap_int_pair_entail_wit_2 :: "bool" where
  "swap_int_pair_entail_wit_2 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  ((cenv_variable_address qcp_selected_env ''temp'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''b'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> y)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p)) |-- (  (store_int_pair p y x)
  ** ((cenv_variable_address qcp_selected_env ''temp'') # INT |-> x)
  ** ((cenv_variable_address qcp_selected_env ''p'') # PTR |-> p))))"

abbreviation swap_int_pair_return_wit_1 :: "bool" where
  "swap_int_pair_return_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (store_int_pair p y x)) |-- (  (store_int_pair p y x))))"

abbreviation swap_int_pair2_return_wit_1 :: "bool" where
  "swap_int_pair2_return_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (store_int_pair p y x)) |-- (  (store_int_pair p y x))))"

abbreviation swap_int_pair2_partial_solve_wit_1 :: "bool" where
  "swap_int_pair2_partial_solve_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (store_int_pair p x y)) |-- (  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> x)
  ** (store_int_pair_y_only p y))))"

abbreviation swap_int_pair2_partial_solve_wit_2 :: "bool" where
  "swap_int_pair2_partial_solve_wit_2 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (store_int_pair p x y)) |-- (  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''b'') # INT |-> y)
  ** (store_int_pair_x_only p x))))"

abbreviation swap_int_pair2_partial_solve_wit_3 :: "bool" where
  "swap_int_pair2_partial_solve_wit_3 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (store_int_pair p x y)) |-- (  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |->_)
  ** (store_int_pair_y_only p y))))"

abbreviation swap_int_pair2_partial_solve_wit_4 :: "bool" where
  "swap_int_pair2_partial_solve_wit_4 \<equiv>
    (\<forall> (y::int) (p::int).
      ((  (store_int_pair p y y)) |-- (  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''b'') # INT |->_)
  ** (store_int_pair_x_only p y))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["store_int_pair_x_only", "store_int_pair_y_only", "store_int_pair"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + swap_simple5_goal_Operations  + qcp_strategy_1: swap_simple5_strategy_goal.swap_simple5_Strategy_Correct 
+
  assumes proof_of_swap_int_pair_entail_wit_1: "swap_int_pair_entail_wit_1"
  and proof_of_swap_int_pair_entail_wit_2: "swap_int_pair_entail_wit_2"
  and proof_of_swap_int_pair_return_wit_1: "swap_int_pair_return_wit_1"
  and proof_of_swap_int_pair2_return_wit_1: "swap_int_pair2_return_wit_1"
  and proof_of_swap_int_pair2_partial_solve_wit_1: "swap_int_pair2_partial_solve_wit_1"
  and proof_of_swap_int_pair2_partial_solve_wit_2: "swap_int_pair2_partial_solve_wit_2"
  and proof_of_swap_int_pair2_partial_solve_wit_3: "swap_int_pair2_partial_solve_wit_3"
  and proof_of_swap_int_pair2_partial_solve_wit_4: "swap_int_pair2_partial_solve_wit_4"

end
