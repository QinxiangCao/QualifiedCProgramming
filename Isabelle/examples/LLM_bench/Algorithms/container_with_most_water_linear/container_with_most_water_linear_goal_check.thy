theory container_with_most_water_linear_goal_check
  imports container_with_most_water_linear_proof_auto container_with_most_water_linear_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: container_with_most_water_linear_goal.VC_Correct 
  by unfold_locales
    (rule container_with_most_water_linear_goal_vc_proofs)+
end

end
