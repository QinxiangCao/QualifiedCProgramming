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
