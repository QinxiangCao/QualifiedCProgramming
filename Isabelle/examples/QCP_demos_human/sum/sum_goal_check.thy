theory sum_goal_check
  imports sum_proof_auto sum_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: sum_goal.VC_Correct 
  by unfold_locales
    (rule sum_goal_vc_proofs)+
end

end
