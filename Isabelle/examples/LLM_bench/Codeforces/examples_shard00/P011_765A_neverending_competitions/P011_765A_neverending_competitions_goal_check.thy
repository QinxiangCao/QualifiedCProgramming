theory P011_765A_neverending_competitions_goal_check
  imports P011_765A_neverending_competitions_proof_auto P011_765A_neverending_competitions_proof_manual "Strategy_array2.array2_strategy_proof" "Strategy_array2_char.array2_char_strategy_proof" "Strategy_array2_ext.array2_ext_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P011_765A_neverending_competitions_goal.VC_Correct 
  by unfold_locales
    (rule P011_765A_neverending_competitions_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
