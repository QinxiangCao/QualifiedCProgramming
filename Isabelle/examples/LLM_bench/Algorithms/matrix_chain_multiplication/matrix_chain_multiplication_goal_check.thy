theory matrix_chain_multiplication_goal_check
  imports matrix_chain_multiplication_proof_auto matrix_chain_multiplication_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: matrix_chain_multiplication_goal.VC_Correct 
  by unfold_locales
    (rule matrix_chain_multiplication_goal_vc_proofs)+
end

end
