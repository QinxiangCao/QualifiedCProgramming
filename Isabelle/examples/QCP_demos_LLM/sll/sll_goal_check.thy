theory sll_goal_check
  imports sll_proof_auto sll_proof_manual "Strategy_sll.sll_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: sll_goal.VC_Correct 
  by unfold_locales
    (rule sll_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
