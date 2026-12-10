theory P010_48A_rock_paper_scissors_goal_check
  imports P010_48A_rock_paper_scissors_proof_auto P010_48A_rock_paper_scissors_proof_manual "Strategy_string.string_strategy_proof" "Strategy_array2.array2_strategy_proof" "Strategy_array2_char.array2_char_strategy_proof" "Strategy_array2_ext.array2_ext_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P010_48A_rock_paper_scissors_goal.VC_Correct 
  by unfold_locales
    (rule P010_48A_rock_paper_scissors_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
