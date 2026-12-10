theory max3_goal_check
  imports max3_proof_auto max3_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: max3_goal.VC_Correct 
  by unfold_locales
    (rule max3_goal_vc_proofs)+
end

end
