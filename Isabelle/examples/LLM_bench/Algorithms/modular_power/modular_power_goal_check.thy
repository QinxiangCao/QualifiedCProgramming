theory modular_power_goal_check
  imports modular_power_proof_auto modular_power_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: modular_power_goal.VC_Correct 
  by unfold_locales
    (rule modular_power_goal_vc_proofs)+
end

end
