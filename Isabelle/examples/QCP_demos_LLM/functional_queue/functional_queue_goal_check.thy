theory functional_queue_goal_check
  imports functional_queue_proof_auto functional_queue_proof_manual "Strategy_sll.sll_strategy_proof" "Strategy_functional_queue.functional_queue_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: functional_queue_goal.VC_Correct 
  by unfold_locales
    (rule functional_queue_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
