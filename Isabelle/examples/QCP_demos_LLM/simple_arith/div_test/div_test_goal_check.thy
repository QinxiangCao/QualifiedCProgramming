theory div_test_goal_check
  imports div_test_proof_auto div_test_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: div_test_goal.VC_Correct 
  by unfold_locales
    (rule div_test_goal_vc_proofs)+
end

end
