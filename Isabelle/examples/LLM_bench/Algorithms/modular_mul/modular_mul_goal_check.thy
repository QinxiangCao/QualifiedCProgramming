theory modular_mul_goal_check
  imports modular_mul_proof_auto modular_mul_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: modular_mul_goal.VC_Correct 
  by unfold_locales
    (rule modular_mul_goal_vc_proofs)+
end

end
