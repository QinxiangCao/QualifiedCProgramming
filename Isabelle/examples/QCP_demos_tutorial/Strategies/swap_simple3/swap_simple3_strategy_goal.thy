theory swap_simple3_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "swap_simple3_lib" "swap_simple3_c_program"
begin

named_theorems swap_simple3_strategy_goal_vc_proofs "Primary VC proofs"

locale swap_simple3_strategy_goal_Operations = QCP32BE_Operations  + CEnv swap_simple3_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> swap_simple3_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("StructPredint_pair", "(swap_simple3_h_program.StructPredint_pair swap_simple3_c_program.ProgramCEnv)"), ("UndefStructPredint_pair", "(swap_simple3_h_program.UndefStructPredint_pair swap_simple3_c_program.ProgramCEnv)"), ("StructPaddingint_pair", "swap_simple3_h_program.StructPaddingint_pair"), ("zero_record_int_pair", "swap_simple3_h_program.zero_record_int_pair"), ("make_record_int_pair", "swap_simple3_h_program.make_record_int_pair"), ("int_pair_a", "swap_simple3_h_program.int_pair_a"), ("int_pair_b", "swap_simple3_h_program.int_pair_b")]\<close>

abbreviation swap_simple3_strategy0 :: "bool" where
  "swap_simple3_strategy0 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((store_int_pair (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''int_pair'')) ''b'')) (sy))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = sx)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''int_pair'')) ''a'')) (sv))))))))))"

abbreviation swap_simple3_strategy1 :: "bool" where
  "swap_simple3_strategy1 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((store_int_pair (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''int_pair'')) ''a'')) (sx))))) **
      ((ALL sv::int.
      (TT &&
        (\<lceil>(sv = sy)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''int_pair'')) ''b'')) (sv))))))))))"

abbreviation swap_simple3_strategy2 :: "bool" where
  "swap_simple3_strategy2 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((store_int_pair (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''int_pair'')) ''b'')) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((poly_undef_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''int_pair'')) ''a''))))))))))"

abbreviation swap_simple3_strategy3 :: "bool" where
  "swap_simple3_strategy3 \<equiv>
    (\<forall> sp sy sx::int.
      ((TT &&
       (emp **
        ((store_int_pair (sp) (sx) (sy))))) |--
      ((TT && (emp **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''int_pair'')) ''a'')) (sx))))) **
      ((TT && (emp)) -*
      (TT && (emp **
        ((poly_undef_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''int_pair'')) ''b''))))))))))"

abbreviation swap_simple3_strategy4 :: "bool" where
  "swap_simple3_strategy4 \<equiv>
    (\<forall> sx sy sp::int.
      ((TT &&
       (emp **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''int_pair'')) ''a'')) (sx))) **
        ((poly_store FET_int ((field_address_for_arch CArch.Arch32.ptr_size qcp_selected_env (sp) (COT_base (FET_struct ''int_pair'')) ''b'')) (sy))))) |--
      ((TT && (emp **
        ((store_int_pair (sp) (sx) (sy))))) **
      ((TT && (emp)) -*
      (TT && (emp))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["store_int_pair"]\<close>

end

locale swap_simple3_Strategy_Correct = QCP32BE_Rules  + swap_simple3_strategy_goal_Operations 
+
  assumes proof_of_swap_simple3_strategy0: "swap_simple3_strategy0"
  and proof_of_swap_simple3_strategy1: "swap_simple3_strategy1"
  and proof_of_swap_simple3_strategy2: "swap_simple3_strategy2"
  and proof_of_swap_simple3_strategy3: "swap_simple3_strategy3"
  and proof_of_swap_simple3_strategy4: "swap_simple3_strategy4"

end
