theory strcmp_goal_check
  imports strcmp_proof_auto strcmp_proof_manual "Strategy_string.string_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: strcmp_goal.VC_Correct 
  by unfold_locales
    (rule strcmp_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
