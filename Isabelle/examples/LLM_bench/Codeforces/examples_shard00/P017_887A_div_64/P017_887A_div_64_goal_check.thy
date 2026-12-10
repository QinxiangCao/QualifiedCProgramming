theory P017_887A_div_64_goal_check
  imports P017_887A_div_64_proof_auto P017_887A_div_64_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P017_887A_div_64_goal.VC_Correct 
  by unfold_locales
    (rule P017_887A_div_64_goal_vc_proofs)+
end

end
