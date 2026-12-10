theory bubble_sort_goal_check
  imports bubble_sort_proof_auto bubble_sort_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: bubble_sort_goal.VC_Correct 
  by unfold_locales
    (rule bubble_sort_goal_vc_proofs)+
end

end
