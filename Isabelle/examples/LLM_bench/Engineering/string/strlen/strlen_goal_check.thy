theory strlen_goal_check
  imports strlen_proof_auto strlen_proof_manual "Strategy_string.string_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: strlen_goal.VC_Correct 
  by unfold_locales
    (rule strlen_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
