theory dll_queue_goal_check
  imports dll_queue_proof_auto dll_queue_proof_manual "Strategy_dll_queue.dll_queue_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: dll_queue_goal.VC_Correct 
  by unfold_locales
    (rule dll_queue_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
