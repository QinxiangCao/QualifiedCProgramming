theory P012_1326A_bad_ugly_numbers_goal_check
  imports P012_1326A_bad_ugly_numbers_proof_auto P012_1326A_bad_ugly_numbers_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P012_1326A_bad_ugly_numbers_goal.VC_Correct 
  by unfold_locales
    (rule P012_1326A_bad_ugly_numbers_goal_vc_proofs)+
end

end
