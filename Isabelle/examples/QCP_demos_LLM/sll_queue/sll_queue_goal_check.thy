theory sll_queue_goal_check
  imports sll_queue_proof_auto sll_queue_proof_manual "Strategy_sll.sll_strategy_proof" "Strategy_sll_queue.sll_queue_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: sll_queue_goal.VC_Correct 
  by unfold_locales
    (rule sll_queue_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
