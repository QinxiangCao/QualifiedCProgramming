theory sieve_of_eratosthenes_goal_check
  imports sieve_of_eratosthenes_proof_auto sieve_of_eratosthenes_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: sieve_of_eratosthenes_goal.VC_Correct 
  by unfold_locales
    (rule sieve_of_eratosthenes_goal_vc_proofs)+
end

end
