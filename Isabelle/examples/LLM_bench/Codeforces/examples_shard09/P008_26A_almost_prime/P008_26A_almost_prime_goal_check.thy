theory P008_26A_almost_prime_goal_check
  imports P008_26A_almost_prime_proof_auto P008_26A_almost_prime_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P008_26A_almost_prime_goal.VC_Correct 
  by unfold_locales
    (rule P008_26A_almost_prime_goal_vc_proofs)+
end

end
