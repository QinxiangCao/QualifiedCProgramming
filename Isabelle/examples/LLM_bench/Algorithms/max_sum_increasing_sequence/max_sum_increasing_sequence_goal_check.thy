theory max_sum_increasing_sequence_goal_check
  imports max_sum_increasing_sequence_proof_auto max_sum_increasing_sequence_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: max_sum_increasing_sequence_goal.VC_Correct 
  by unfold_locales
    (rule max_sum_increasing_sequence_goal_vc_proofs)+
end

end
