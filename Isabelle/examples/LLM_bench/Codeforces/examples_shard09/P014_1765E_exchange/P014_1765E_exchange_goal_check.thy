theory P014_1765E_exchange_goal_check
  imports P014_1765E_exchange_proof_auto P014_1765E_exchange_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P014_1765E_exchange_goal.VC_Correct 
  by unfold_locales
    (rule P014_1765E_exchange_goal_vc_proofs)+
end

end
