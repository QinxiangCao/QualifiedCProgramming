theory P002_1747A_two_groups_goal_check
  imports P002_1747A_two_groups_proof_auto P002_1747A_two_groups_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P002_1747A_two_groups_goal.VC_Correct 
  by unfold_locales
    (rule P002_1747A_two_groups_goal_vc_proofs)+
end

end
