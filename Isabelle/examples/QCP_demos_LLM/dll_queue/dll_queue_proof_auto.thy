theory dll_queue_proof_auto
  imports dll_queue_goal "Strategy_dll_queue.dll_queue_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: dll_queue_goal.dll_queue_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("StructPredqueue", "(dll_queue_def_h_program.StructPredqueue dll_queue_c_program.ProgramCEnv)"), ("UndefStructPredqueue", "(dll_queue_def_h_program.UndefStructPredqueue dll_queue_c_program.ProgramCEnv)"), ("StructPaddingqueue", "dll_queue_def_h_program.StructPaddingqueue"), ("zero_record_queue", "dll_queue_def_h_program.zero_record_queue"), ("make_record_queue", "dll_queue_def_h_program.make_record_queue"), ("queue_head", "dll_queue_def_h_program.queue_head"), ("queue_tail", "dll_queue_def_h_program.queue_tail"), ("StructPredlist", "(dll_queue_def_h_program.StructPredlist dll_queue_c_program.ProgramCEnv)"), ("UndefStructPredlist", "(dll_queue_def_h_program.UndefStructPredlist dll_queue_c_program.ProgramCEnv)"), ("StructPaddinglist", "dll_queue_def_h_program.StructPaddinglist"), ("zero_record_list", "dll_queue_def_h_program.zero_record_list"), ("make_record_list", "dll_queue_def_h_program.make_record_list"), ("list_data", "dll_queue_def_h_program.list_data"), ("list_next", "dll_queue_def_h_program.list_next"), ("list_prev", "dll_queue_def_h_program.list_prev")]\<close>

lemma proof_of_enqueue_safety_wit_1 [dll_queue_goal_vc_proofs]: "vc.enqueue_safety_wit_1"
  sorry

lemma proof_of_enqueue_safety_wit_2 [dll_queue_goal_vc_proofs]: "vc.enqueue_safety_wit_2"
  sorry

lemma proof_of_enqueue_safety_wit_3 [dll_queue_goal_vc_proofs]: "vc.enqueue_safety_wit_3"
  sorry

lemma proof_of_enqueue_safety_wit_4 [dll_queue_goal_vc_proofs]: "vc.enqueue_safety_wit_4"
  sorry

lemma proof_of_enqueue_partial_solve_wit_1 [dll_queue_goal_vc_proofs]: "vc.enqueue_partial_solve_wit_1"
  sorry

lemma proof_of_dequeue_safety_wit_1 [dll_queue_goal_vc_proofs]: "vc.dequeue_safety_wit_1"
  sorry

lemma proof_of_dequeue_safety_wit_2 [dll_queue_goal_vc_proofs]: "vc.dequeue_safety_wit_2"
  sorry

lemma proof_of_dequeue_safety_wit_3 [dll_queue_goal_vc_proofs]: "vc.dequeue_safety_wit_3"
  sorry

lemma proof_of_dequeue_partial_solve_wit_1 [dll_queue_goal_vc_proofs]: "vc.dequeue_partial_solve_wit_1"
  sorry

end

end
