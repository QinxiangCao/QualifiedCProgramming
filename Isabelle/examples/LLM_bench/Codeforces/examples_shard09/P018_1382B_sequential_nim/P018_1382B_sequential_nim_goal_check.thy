theory P018_1382B_sequential_nim_goal_check
  imports P018_1382B_sequential_nim_proof_auto P018_1382B_sequential_nim_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P018_1382B_sequential_nim_goal.VC_Correct 
  by unfold_locales
    (rule P018_1382B_sequential_nim_goal_vc_proofs)+
end

end
