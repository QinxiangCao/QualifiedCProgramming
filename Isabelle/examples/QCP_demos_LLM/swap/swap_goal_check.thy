theory swap_goal_check
  imports swap_proof_auto swap_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: swap_goal.VC_Correct 
  by unfold_locales
    (rule swap_goal_vc_proofs)+
end

end
