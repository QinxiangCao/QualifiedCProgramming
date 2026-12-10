theory swap_simple5_goal_check
  imports swap_simple5_proof_auto swap_simple5_proof_manual "Strategy_swap_simple5.swap_simple5_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: swap_simple5_goal.VC_Correct 
  by unfold_locales
    (rule swap_simple5_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
