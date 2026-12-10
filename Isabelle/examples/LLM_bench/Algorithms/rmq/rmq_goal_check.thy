theory rmq_goal_check
  imports rmq_proof_auto rmq_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: rmq_goal.VC_Correct 
  by unfold_locales
    (rule rmq_goal_vc_proofs)+
end

end
