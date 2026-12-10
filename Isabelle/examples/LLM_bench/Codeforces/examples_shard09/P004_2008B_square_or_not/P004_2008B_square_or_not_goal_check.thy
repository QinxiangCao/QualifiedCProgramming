theory P004_2008B_square_or_not_goal_check
  imports P004_2008B_square_or_not_proof_auto P004_2008B_square_or_not_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P004_2008B_square_or_not_goal.VC_Correct 
  by unfold_locales
    (rule P004_2008B_square_or_not_goal_vc_proofs)+
end

end
