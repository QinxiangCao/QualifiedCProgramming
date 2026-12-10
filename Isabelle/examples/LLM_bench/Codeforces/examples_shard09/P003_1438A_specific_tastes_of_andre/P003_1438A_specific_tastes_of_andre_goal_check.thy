theory P003_1438A_specific_tastes_of_andre_goal_check
  imports P003_1438A_specific_tastes_of_andre_proof_auto P003_1438A_specific_tastes_of_andre_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P003_1438A_specific_tastes_of_andre_goal.VC_Correct 
  by unfold_locales
    (rule P003_1438A_specific_tastes_of_andre_goal_vc_proofs)+
end

end
