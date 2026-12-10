theory memchr_goal_check
  imports memchr_proof_auto memchr_proof_manual "Strategy_string.string_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: memchr_goal.VC_Correct 
  by unfold_locales
    (rule memchr_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
