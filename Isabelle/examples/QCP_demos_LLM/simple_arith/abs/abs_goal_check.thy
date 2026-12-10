theory abs_goal_check
  imports abs_proof_auto abs_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: abs_goal.VC_Correct 
  by unfold_locales
    (rule abs_goal_vc_proofs)+
end

end
