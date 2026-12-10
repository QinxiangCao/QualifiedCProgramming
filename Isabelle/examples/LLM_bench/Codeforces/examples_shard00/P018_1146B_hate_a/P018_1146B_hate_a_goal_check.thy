theory P018_1146B_hate_a_goal_check
  imports P018_1146B_hate_a_proof_auto P018_1146B_hate_a_proof_manual "Strategy_string.string_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P018_1146B_hate_a_goal.VC_Correct 
  by unfold_locales
    (rule P018_1146B_hate_a_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
