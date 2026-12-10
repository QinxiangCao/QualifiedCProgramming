theory test_prime_goal_check
  imports test_prime_proof_auto test_prime_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: test_prime_goal.VC_Correct 
  by unfold_locales
    (rule test_prime_goal_vc_proofs)+
end

end
