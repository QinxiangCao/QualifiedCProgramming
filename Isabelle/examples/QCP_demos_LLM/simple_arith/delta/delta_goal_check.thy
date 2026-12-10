theory delta_goal_check
  imports delta_proof_auto delta_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: delta_goal.VC_Correct 
  by unfold_locales
    (rule delta_goal_vc_proofs)+
end

end
