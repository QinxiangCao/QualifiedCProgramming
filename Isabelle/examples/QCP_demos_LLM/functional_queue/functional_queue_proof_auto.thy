theory functional_queue_proof_auto
  imports functional_queue_goal "Strategy_sll.sll_strategy_proof" "Strategy_functional_queue.functional_queue_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: functional_queue_goal.functional_queue_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

local_setup \<open>Printer_External_Syntax.bind [("StructPredqueue", "(functional_queue_def_h_program.StructPredqueue functional_queue_c_program.ProgramCEnv)"), ("UndefStructPredqueue", "(functional_queue_def_h_program.UndefStructPredqueue functional_queue_c_program.ProgramCEnv)"), ("StructPaddingqueue", "functional_queue_def_h_program.StructPaddingqueue"), ("zero_record_queue", "functional_queue_def_h_program.zero_record_queue"), ("make_record_queue", "functional_queue_def_h_program.make_record_queue"), ("queue_l1", "functional_queue_def_h_program.queue_l1"), ("queue_l2", "functional_queue_def_h_program.queue_l2"), ("StructPredlist", "(sll_def_h_program.StructPredlist functional_queue_c_program.ProgramCEnv)"), ("UndefStructPredlist", "(sll_def_h_program.UndefStructPredlist functional_queue_c_program.ProgramCEnv)"), ("StructPaddinglist", "sll_def_h_program.StructPaddinglist"), ("zero_record_list", "sll_def_h_program.zero_record_list"), ("make_record_list", "sll_def_h_program.make_record_list"), ("list_data", "sll_def_h_program.list_data"), ("list_next", "sll_def_h_program.list_next")]\<close>

lemma proof_of_push_return_wit_1 [functional_queue_goal_vc_proofs]: "vc.push_return_wit_1"
  sorry

lemma proof_of_push_partial_solve_wit_1 [functional_queue_goal_vc_proofs]: "vc.push_partial_solve_wit_1"
  sorry

lemma proof_of_pop_return_wit_1 [functional_queue_goal_vc_proofs]: "vc.pop_return_wit_1"
  sorry

lemma proof_of_pop_partial_solve_wit_1 [functional_queue_goal_vc_proofs]: "vc.pop_partial_solve_wit_1"
  sorry

lemma proof_of_pop_partial_solve_wit_2 [functional_queue_goal_vc_proofs]: "vc.pop_partial_solve_wit_2"
  sorry

lemma proof_of_enqueue_partial_solve_wit_1 [functional_queue_goal_vc_proofs]: "vc.enqueue_partial_solve_wit_1"
  sorry

lemma proof_of_dequeue_safety_wit_1 [functional_queue_goal_vc_proofs]: "vc.dequeue_safety_wit_1"
  sorry

lemma proof_of_dequeue_safety_wit_2 [functional_queue_goal_vc_proofs]: "vc.dequeue_safety_wit_2"
  sorry

lemma proof_of_dequeue_entail_wit_4_2 [functional_queue_goal_vc_proofs]: "vc.dequeue_entail_wit_4_2"
  sorry

lemma proof_of_dequeue_partial_solve_wit_1 [functional_queue_goal_vc_proofs]: "vc.dequeue_partial_solve_wit_1"
  sorry

lemma proof_of_dequeue_partial_solve_wit_2 [functional_queue_goal_vc_proofs]: "vc.dequeue_partial_solve_wit_2"
  sorry

end

end
