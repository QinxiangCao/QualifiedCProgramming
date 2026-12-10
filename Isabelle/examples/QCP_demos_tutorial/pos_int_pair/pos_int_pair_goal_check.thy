theory pos_int_pair_goal_check
  imports pos_int_pair_proof_auto pos_int_pair_proof_manual "Strategy_pos_int_pair.pos_int_pair_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: pos_int_pair_goal.VC_Correct 
  by unfold_locales
    (rule pos_int_pair_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
