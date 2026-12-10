theory strcpy_goal_check
  imports strcpy_proof_auto strcpy_proof_manual "Strategy_string.string_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: strcpy_goal.VC_Correct 
  by unfold_locales
    (rule strcpy_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
