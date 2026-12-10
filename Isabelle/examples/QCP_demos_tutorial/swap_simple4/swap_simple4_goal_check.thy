theory swap_simple4_goal_check
  imports swap_simple4_proof_auto swap_simple4_proof_manual "Strategy_swap_simple4.swap_simple4_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: swap_simple4_goal.VC_Correct 
  by unfold_locales
    (rule swap_simple4_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
