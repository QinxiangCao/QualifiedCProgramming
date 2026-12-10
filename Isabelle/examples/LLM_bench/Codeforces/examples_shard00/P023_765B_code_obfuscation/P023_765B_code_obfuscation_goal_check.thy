theory P023_765B_code_obfuscation_goal_check
  imports P023_765B_code_obfuscation_proof_auto P023_765B_code_obfuscation_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P023_765B_code_obfuscation_goal.VC_Correct 
  by unfold_locales
    (rule P023_765B_code_obfuscation_goal_vc_proofs)+
end

end
