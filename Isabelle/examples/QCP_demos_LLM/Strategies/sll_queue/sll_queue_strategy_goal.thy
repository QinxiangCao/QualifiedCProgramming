theory sll_queue_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "Strategy_sll.sll_lib" "sll_queue_lib" "sll_queue_c_program"
begin

named_theorems sll_queue_strategy_goal_vc_proofs "Primary VC proofs"

locale sll_queue_strategy_goal_Operations = QCP32BE_Operations  + CEnv sll_queue_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> sll_queue_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("StructPredqueue", "(sll_queue_def_h_program.StructPredqueue sll_queue_c_program.ProgramCEnv)"), ("UndefStructPredqueue", "(sll_queue_def_h_program.UndefStructPredqueue sll_queue_c_program.ProgramCEnv)"), ("StructPaddingqueue", "sll_queue_def_h_program.StructPaddingqueue"), ("zero_record_queue", "sll_queue_def_h_program.zero_record_queue"), ("make_record_queue", "sll_queue_def_h_program.make_record_queue"), ("queue_head", "sll_queue_def_h_program.queue_head"), ("queue_tail", "sll_queue_def_h_program.queue_tail"), ("StructPredlist", "(sll_def_h_program.StructPredlist sll_queue_c_program.ProgramCEnv)"), ("UndefStructPredlist", "(sll_def_h_program.UndefStructPredlist sll_queue_c_program.ProgramCEnv)"), ("StructPaddinglist", "sll_def_h_program.StructPaddinglist"), ("zero_record_list", "sll_def_h_program.zero_record_list"), ("make_record_list", "sll_def_h_program.make_record_list"), ("list_data", "sll_def_h_program.list_data"), ("list_next", "sll_def_h_program.list_next")]\<close>

abbreviation sll_queue_strategy0 :: "bool" where
  "sll_queue_strategy0 \<equiv>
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

abbreviation sll_queue_strategy1 :: "bool" where
  "sll_queue_strategy1 \<equiv>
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

locale sll_queue_Strategy_Correct = QCP32BE_Rules  + sll_queue_strategy_goal_Operations 
+
  assumes proof_of_sll_queue_strategy0: "sll_queue_strategy0"
  and proof_of_sll_queue_strategy1: "sll_queue_strategy1"

end
