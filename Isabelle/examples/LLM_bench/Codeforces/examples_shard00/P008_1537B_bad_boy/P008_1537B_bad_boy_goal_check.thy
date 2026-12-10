theory P008_1537B_bad_boy_goal_check
  imports P008_1537B_bad_boy_proof_auto P008_1537B_bad_boy_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P008_1537B_bad_boy_goal.VC_Correct 
  by unfold_locales
    (rule P008_1537B_bad_boy_goal_vc_proofs)+
end

end
