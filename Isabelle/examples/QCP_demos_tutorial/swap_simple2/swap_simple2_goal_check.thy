theory swap_simple2_goal_check
  imports swap_simple2_proof_auto swap_simple2_proof_manual "Strategy_swap_simple2.swap_simple2_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: swap_simple2_goal.VC_Correct 
  by unfold_locales
    (rule swap_simple2_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
