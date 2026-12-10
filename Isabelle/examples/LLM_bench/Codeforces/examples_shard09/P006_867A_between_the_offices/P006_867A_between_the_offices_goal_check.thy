theory P006_867A_between_the_offices_goal_check
  imports P006_867A_between_the_offices_proof_auto P006_867A_between_the_offices_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P006_867A_between_the_offices_goal.VC_Correct 
  by unfold_locales
    (rule P006_867A_between_the_offices_goal_vc_proofs)+
end

end
