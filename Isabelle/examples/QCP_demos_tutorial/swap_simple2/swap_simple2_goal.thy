theory swap_simple2_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_swap_simple2.swap_simple2_lib" "Strategy_swap_simple2.swap_simple2_strategy_goal" "swap_simple2_c_program"
begin

named_theorems swap_simple2_goal_vc_proofs "Primary VC proofs"

locale swap_simple2_goal_Operations = QCP32BE_Operations  + CEnv swap_simple2_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> swap_simple2_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("StructPredint_pair", "(swap_simple2_h_program.StructPredint_pair swap_simple2_c_program.ProgramCEnv)"), ("UndefStructPredint_pair", "(swap_simple2_h_program.UndefStructPredint_pair swap_simple2_c_program.ProgramCEnv)"), ("StructPaddingint_pair", "swap_simple2_h_program.StructPaddingint_pair"), ("zero_record_int_pair", "swap_simple2_h_program.zero_record_int_pair"), ("make_record_int_pair", "swap_simple2_h_program.make_record_int_pair"), ("int_pair_a", "swap_simple2_h_program.int_pair_a"), ("int_pair_b", "swap_simple2_h_program.int_pair_b")]\<close>

abbreviation swap_int_pair_return_wit_1 :: "bool" where
  "swap_int_pair_return_wit_1 \<equiv>
    (
(\<forall> (x::int) (y::int) (p::int).
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> y)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''b'') # INT |-> x)) |-- (  (store_int_pair p y x))))) \<or>
(
(\<forall> (x::int) (y::int) (p::int).
      ((x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (x >= INT_MIN) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> y)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''b'') # INT |-> x)) |-- (  (store_int_pair p y x))))))"

abbreviation swap_int_pair_return_wit_1_split_goal_spatial :: "bool" where
  "swap_int_pair_return_wit_1_split_goal_spatial \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((x <= INT_MAX) \<longrightarrow>
      (y <= INT_MAX) \<longrightarrow>
      (x >= INT_MIN) \<longrightarrow>
      (y >= INT_MIN) \<longrightarrow>
      ((  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> y)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''b'') # INT |-> x)) |-- (  (store_int_pair p y x)))))"

abbreviation swap_int_pair_partial_solve_wit_1 :: "bool" where
  "swap_int_pair_partial_solve_wit_1 \<equiv>
    (\<forall> (x::int) (y::int) (p::int).
      ((  (store_int_pair p x y)) |-- (  ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''a'') # INT |-> x)
  ** ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (p) (COT_base (FET_struct ''int_pair'')) ''b'') # INT |-> y))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["INT_MIN", "INT_MAX", "store_int_pair"]\<close>

end

locale VC_Correct = QCP32BE_Rules  + swap_simple2_goal_Operations  + qcp_strategy_1: swap_simple2_strategy_goal.swap_simple2_Strategy_Correct 
+
  assumes proof_of_swap_int_pair_return_wit_1: "swap_int_pair_return_wit_1"
  and proof_of_swap_int_pair_partial_solve_wit_1: "swap_int_pair_partial_solve_wit_1"

end
