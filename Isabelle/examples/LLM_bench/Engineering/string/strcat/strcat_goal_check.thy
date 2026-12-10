theory strcat_goal_check
  imports strcat_proof_auto strcat_proof_manual "Strategy_string.string_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: strcat_goal.VC_Correct 
  by unfold_locales
    (rule strcat_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
