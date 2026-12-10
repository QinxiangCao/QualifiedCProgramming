theory search_goal_check
  imports search_proof_auto search_proof_manual "Strategy_string.string_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: search_goal.VC_Correct 
  by unfold_locales
    (rule search_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
