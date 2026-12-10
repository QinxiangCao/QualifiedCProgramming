theory linear_modular_inverse_goal_check
  imports linear_modular_inverse_proof_auto linear_modular_inverse_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: linear_modular_inverse_goal.VC_Correct 
  by unfold_locales
    (rule linear_modular_inverse_goal_vc_proofs)+
end

end
