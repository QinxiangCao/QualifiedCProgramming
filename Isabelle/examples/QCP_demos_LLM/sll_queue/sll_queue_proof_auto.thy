theory sll_queue_proof_auto
  imports sll_queue_goal "Strategy_sll.sll_strategy_proof" "Strategy_sll_queue.sll_queue_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: sll_queue_goal.sll_queue_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("StructPredqueue", "(sll_queue_def_h_program.StructPredqueue sll_queue_c_program.ProgramCEnv)"), ("UndefStructPredqueue", "(sll_queue_def_h_program.UndefStructPredqueue sll_queue_c_program.ProgramCEnv)"), ("StructPaddingqueue", "sll_queue_def_h_program.StructPaddingqueue"), ("zero_record_queue", "sll_queue_def_h_program.zero_record_queue"), ("make_record_queue", "sll_queue_def_h_program.make_record_queue"), ("queue_head", "sll_queue_def_h_program.queue_head"), ("queue_tail", "sll_queue_def_h_program.queue_tail"), ("StructPredlist", "(sll_def_h_program.StructPredlist sll_queue_c_program.ProgramCEnv)"), ("UndefStructPredlist", "(sll_def_h_program.UndefStructPredlist sll_queue_c_program.ProgramCEnv)"), ("StructPaddinglist", "sll_def_h_program.StructPaddinglist"), ("zero_record_list", "sll_def_h_program.zero_record_list"), ("make_record_list", "sll_def_h_program.make_record_list"), ("list_data", "sll_def_h_program.list_data"), ("list_next", "sll_def_h_program.list_next")]\<close>

lemma proof_of_enqueue_partial_solve_wit_1 [sll_queue_goal_vc_proofs]: "vc.enqueue_partial_solve_wit_1"
  sorry

lemma proof_of_dequeue_partial_solve_wit_1 [sll_queue_goal_vc_proofs]: "vc.dequeue_partial_solve_wit_1"
  sorry

lemma proof_of_init_empty_queue_partial_solve_wit_1 [sll_queue_goal_vc_proofs]: "vc.init_empty_queue_partial_solve_wit_1"
  sorry

lemma proof_of_init_empty_queue_partial_solve_wit_2 [sll_queue_goal_vc_proofs]: "vc.init_empty_queue_partial_solve_wit_2"
  sorry

end

end
