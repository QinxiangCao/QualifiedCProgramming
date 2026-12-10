theory multiinv_examples_goal_check
  imports multiinv_examples_proof_auto multiinv_examples_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: multiinv_examples_goal.VC_Correct 
  by unfold_locales
    (rule multiinv_examples_goal_vc_proofs)+
end

end
