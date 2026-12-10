theory P020_1994B_fun_game_goal_check
  imports P020_1994B_fun_game_proof_auto P020_1994B_fun_game_proof_manual "Strategy_string.string_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P020_1994B_fun_game_goal.VC_Correct 
  by unfold_locales
    (rule P020_1994B_fun_game_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
