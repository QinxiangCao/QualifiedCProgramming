theory P029_817A_treasure_hunt_goal_check
  imports P029_817A_treasure_hunt_proof_auto P029_817A_treasure_hunt_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P029_817A_treasure_hunt_goal.VC_Correct 
  by unfold_locales
    (rule P029_817A_treasure_hunt_goal_vc_proofs)+
end

end
