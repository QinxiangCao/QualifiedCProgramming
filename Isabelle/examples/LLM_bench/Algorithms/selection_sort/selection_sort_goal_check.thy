theory selection_sort_goal_check
  imports selection_sort_proof_auto selection_sort_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: selection_sort_goal.VC_Correct 
  by unfold_locales
    (rule selection_sort_goal_vc_proofs)+
end

end
