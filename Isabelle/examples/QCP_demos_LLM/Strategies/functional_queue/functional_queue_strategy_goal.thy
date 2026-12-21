theory functional_queue_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_sll.sll_lib" "functional_queue_lib" "functional_queue_c_program"
begin

named_theorems functional_queue_strategy_goal_vc_proofs "Primary VC proofs"

locale functional_queue_strategy_goal_Operations = QCP32BE_Operations  + CEnv functional_queue_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> functional_queue_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("StructPredqueue", "(functional_queue_def_h_program.StructPredqueue functional_queue_c_program.ProgramCEnv)"), ("UndefStructPredqueue", "(functional_queue_def_h_program.UndefStructPredqueue functional_queue_c_program.ProgramCEnv)"), ("StructPaddingqueue", "functional_queue_def_h_program.StructPaddingqueue"), ("zero_record_queue", "functional_queue_def_h_program.zero_record_queue"), ("make_record_queue", "functional_queue_def_h_program.make_record_queue"), ("queue_l1", "functional_queue_def_h_program.queue_l1"), ("queue_l2", "functional_queue_def_h_program.queue_l2"), ("StructPredlist", "(sll_def_h_program.StructPredlist functional_queue_c_program.ProgramCEnv)"), ("UndefStructPredlist", "(sll_def_h_program.UndefStructPredlist functional_queue_c_program.ProgramCEnv)"), ("StructPaddinglist", "sll_def_h_program.StructPaddinglist"), ("zero_record_list", "sll_def_h_program.zero_record_list"), ("make_record_list", "sll_def_h_program.make_record_list"), ("list_data", "sll_def_h_program.list_data"), ("list_next", "sll_def_h_program.list_next")]\<close>

abbreviation functional_queue_strategy0 :: "bool" where
  "functional_queue_strategy0 \<equiv>
    (\<forall> sp::int. \<forall> sl0::(int list).
      ((TT &&
       (emp **
        ((store_queue (sp) (sl0))))) |--
      ((TT && (emp)) **
      ((ALL sl1::(int list).
      (TT &&
        (\<lceil>(sl0 = sl1)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((store_queue (sp) (sl1))))))))))"

abbreviation functional_queue_strategy1 :: "bool" where
  "functional_queue_strategy1 \<equiv>
    ((TT &&
       (emp)) |--
      ((TT && (emp)) **
      ((ALL sl1::(int list).
      (ALL sl2::(int list).
      (ALL sx2::int.
      (ALL sx1::int.
      (TT &&
        (\<lceil>(sx1 = sx2)\<rceil>\<^sub>p) &&
        (\<lceil>(sl1 = sl2)\<rceil>\<^sub>p) && (emp)) -*
      (TT &&
        (\<lceil>(((#) (sx1) (sl1) :: (int list)) = ((#) (sx2) (sl2) :: (int list)))\<rceil>\<^sub>p) && (emp)))))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["(#)", "store_queue"]\<close>

end

locale functional_queue_Strategy_Correct = QCP32BE_Rules  + functional_queue_strategy_goal_Operations 
+
  assumes proof_of_functional_queue_strategy0: "functional_queue_strategy0"
  and proof_of_functional_queue_strategy1: "functional_queue_strategy1"

end
