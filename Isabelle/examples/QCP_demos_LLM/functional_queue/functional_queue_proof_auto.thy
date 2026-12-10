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
