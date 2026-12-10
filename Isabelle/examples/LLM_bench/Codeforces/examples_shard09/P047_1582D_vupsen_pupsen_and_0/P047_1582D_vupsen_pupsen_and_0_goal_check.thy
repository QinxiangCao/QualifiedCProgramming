theory P047_1582D_vupsen_pupsen_and_0_goal_check
  imports P047_1582D_vupsen_pupsen_and_0_proof_auto P047_1582D_vupsen_pupsen_and_0_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P047_1582D_vupsen_pupsen_and_0_goal.VC_Correct 
  by unfold_locales
    (rule P047_1582D_vupsen_pupsen_and_0_goal_vc_proofs)+
end

end
