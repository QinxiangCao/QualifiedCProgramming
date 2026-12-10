theory P005_1891A_sorting_with_twos_goal_check
  imports P005_1891A_sorting_with_twos_proof_auto P005_1891A_sorting_with_twos_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P005_1891A_sorting_with_twos_goal.VC_Correct 
  by unfold_locales
    (rule P005_1891A_sorting_with_twos_goal_vc_proofs)+
end

end
