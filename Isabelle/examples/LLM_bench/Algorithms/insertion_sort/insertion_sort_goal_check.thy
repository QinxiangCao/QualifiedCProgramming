theory insertion_sort_goal_check
  imports insertion_sort_proof_auto insertion_sort_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: insertion_sort_goal.VC_Correct 
  by unfold_locales
    (rule insertion_sort_goal_vc_proofs)+
end

end
