theory swap_simple3_goal_check
  imports swap_simple3_proof_auto swap_simple3_proof_manual "Strategy_swap_simple3.swap_simple3_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: swap_simple3_goal.VC_Correct 
  by unfold_locales
    (rule swap_simple3_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
