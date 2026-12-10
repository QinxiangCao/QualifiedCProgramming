theory swap_simple1_goal_check
  imports swap_simple1_proof_auto swap_simple1_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: swap_simple1_goal.VC_Correct 
  by unfold_locales
    (rule swap_simple1_goal_vc_proofs)+
end

end
