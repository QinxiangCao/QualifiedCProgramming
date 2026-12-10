theory gcd_goal_check
  imports gcd_proof_auto gcd_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: gcd_goal.VC_Correct 
  by unfold_locales
    (rule gcd_goal_vc_proofs)+
end

end
