theory modular_inverse_goal_check
  imports modular_inverse_proof_auto modular_inverse_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: modular_inverse_goal.VC_Correct 
  by unfold_locales
    (rule modular_inverse_goal_vc_proofs)+
end

end
