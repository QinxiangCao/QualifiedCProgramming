theory dll_queue_strategy_goal
  imports "SimpleC_Printer_Interface.IsabellePrinterPrelude" "dll_queue_lib" "dll_queue_c_program"
begin

named_theorems dll_queue_strategy_goal_vc_proofs "Primary VC proofs"

locale dll_queue_strategy_goal_Operations = QCP32BE_Operations  + CEnv dll_queue_c_program.ProgramCEnv
begin
unbundle qcp_sac
unbundle qcp_typed_store
unbundle qcp_c_notation

unbundle qcp_integer_notation

abbreviation qcp_selected_env where "qcp_selected_env \<equiv> dll_queue_c_program.ProgramCEnv"

local_setup \<open>Printer_External_Syntax.bind [("StructPredqueue", "(dll_queue_def_h_program.StructPredqueue dll_queue_c_program.ProgramCEnv)"), ("UndefStructPredqueue", "(dll_queue_def_h_program.UndefStructPredqueue dll_queue_c_program.ProgramCEnv)"), ("StructPaddingqueue", "dll_queue_def_h_program.StructPaddingqueue"), ("zero_record_queue", "dll_queue_def_h_program.zero_record_queue"), ("make_record_queue", "dll_queue_def_h_program.make_record_queue"), ("queue_head", "dll_queue_def_h_program.queue_head"), ("queue_tail", "dll_queue_def_h_program.queue_tail"), ("StructPredlist", "(dll_queue_def_h_program.StructPredlist dll_queue_c_program.ProgramCEnv)"), ("UndefStructPredlist", "(dll_queue_def_h_program.UndefStructPredlist dll_queue_c_program.ProgramCEnv)"), ("StructPaddinglist", "dll_queue_def_h_program.StructPaddinglist"), ("zero_record_list", "dll_queue_def_h_program.zero_record_list"), ("make_record_list", "dll_queue_def_h_program.make_record_list"), ("list_data", "dll_queue_def_h_program.list_data"), ("list_next", "dll_queue_def_h_program.list_next"), ("list_prev", "dll_queue_def_h_program.list_prev")]\<close>

abbreviation dll_queue_strategy0 :: "bool" where
  "dll_queue_strategy0 \<equiv>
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

abbreviation dll_queue_strategy1 :: "bool" where
  "dll_queue_strategy1 \<equiv>
    (\<forall> sp sq::int. \<forall> sl0::(int list). \<forall> sr::int.
      ((TT &&
       (emp **
        ((dllseg (sp) ((0::int)) (sq) (sr) (sl0))))) |--
      ((TT && (emp)) **
      ((ALL sl1::(int list).
      (TT &&
        (\<lceil>(sl0 = sl1)\<rceil>\<^sub>p) && (emp)) -*
      (TT && (emp **
        ((dllseg (sp) ((0::int)) (sq) (sr) (sl1))))))))))"

ML_val \<open>Printer_External_Syntax.check @{context} ["dllseg", "store_queue"]\<close>

end

locale dll_queue_Strategy_Correct = QCP32BE_Rules  + dll_queue_strategy_goal_Operations 
+
  assumes proof_of_dll_queue_strategy0: "dll_queue_strategy0"
  and proof_of_dll_queue_strategy1: "dll_queue_strategy1"

end
