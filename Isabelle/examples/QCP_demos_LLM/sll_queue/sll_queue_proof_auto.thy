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
