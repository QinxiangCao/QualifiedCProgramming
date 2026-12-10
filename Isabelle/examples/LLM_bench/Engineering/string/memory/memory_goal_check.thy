theory memory_goal_check
  imports memory_proof_auto memory_proof_manual "Strategy_string.string_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: memory_goal.VC_Correct 
  by unfold_locales
    (rule memory_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
