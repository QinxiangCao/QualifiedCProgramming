theory P027_1800D_remove_two_letters_goal_check
  imports P027_1800D_remove_two_letters_proof_auto P027_1800D_remove_two_letters_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P027_1800D_remove_two_letters_goal.VC_Correct 
  by unfold_locales
    (rule P027_1800D_remove_two_letters_goal_vc_proofs)+
end

end
