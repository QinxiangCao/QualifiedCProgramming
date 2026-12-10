theory longest_increasing_subsequence_goal_check
  imports longest_increasing_subsequence_proof_auto longest_increasing_subsequence_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: longest_increasing_subsequence_goal.VC_Correct 
  by unfold_locales
    (rule longest_increasing_subsequence_goal_vc_proofs)+
end

end
