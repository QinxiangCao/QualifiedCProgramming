theory optimized_selection_sort_goal_check
  imports optimized_selection_sort_proof_auto optimized_selection_sort_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: optimized_selection_sort_goal.VC_Correct 
  by unfold_locales
    (rule optimized_selection_sort_goal_vc_proofs)+
end

end
