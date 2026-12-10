theory P021_602A_two_bases_goal_check
  imports P021_602A_two_bases_proof_auto P021_602A_two_bases_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P021_602A_two_bases_goal.VC_Correct 
  by unfold_locales
    (rule P021_602A_two_bases_goal_vc_proofs)+
end

end
