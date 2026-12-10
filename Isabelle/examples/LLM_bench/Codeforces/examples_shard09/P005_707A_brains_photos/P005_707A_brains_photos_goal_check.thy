theory P005_707A_brains_photos_goal_check
  imports P005_707A_brains_photos_proof_auto P005_707A_brains_photos_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P005_707A_brains_photos_goal.VC_Correct 
  by unfold_locales
    (rule P005_707A_brains_photos_goal_vc_proofs)+
end

end
