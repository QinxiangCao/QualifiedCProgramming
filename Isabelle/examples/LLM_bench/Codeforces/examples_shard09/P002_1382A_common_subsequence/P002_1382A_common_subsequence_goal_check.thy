theory P002_1382A_common_subsequence_goal_check
  imports P002_1382A_common_subsequence_proof_auto P002_1382A_common_subsequence_proof_manual "Strategy_string.string_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P002_1382A_common_subsequence_goal.VC_Correct 
  by unfold_locales
    (rule P002_1382A_common_subsequence_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
