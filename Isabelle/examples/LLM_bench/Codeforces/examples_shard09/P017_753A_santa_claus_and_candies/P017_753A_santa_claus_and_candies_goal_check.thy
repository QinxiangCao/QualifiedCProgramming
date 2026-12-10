theory P017_753A_santa_claus_and_candies_goal_check
  imports P017_753A_santa_claus_and_candies_proof_auto P017_753A_santa_claus_and_candies_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P017_753A_santa_claus_and_candies_goal.VC_Correct 
  by unfold_locales
    (rule P017_753A_santa_claus_and_candies_goal_vc_proofs)+
end

end
