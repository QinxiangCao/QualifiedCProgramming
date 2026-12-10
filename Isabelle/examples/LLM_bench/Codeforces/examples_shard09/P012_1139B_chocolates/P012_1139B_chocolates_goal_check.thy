theory P012_1139B_chocolates_goal_check
  imports P012_1139B_chocolates_proof_auto P012_1139B_chocolates_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P012_1139B_chocolates_goal.VC_Correct 
  by unfold_locales
    (rule P012_1139B_chocolates_goal_vc_proofs)+
end

end
