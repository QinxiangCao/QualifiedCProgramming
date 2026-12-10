theory P021_2030C_a_true_battle_goal_check
  imports P021_2030C_a_true_battle_proof_auto P021_2030C_a_true_battle_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P021_2030C_a_true_battle_goal.VC_Correct 
  by unfold_locales
    (rule P021_2030C_a_true_battle_goal_vc_proofs)+
end

end
