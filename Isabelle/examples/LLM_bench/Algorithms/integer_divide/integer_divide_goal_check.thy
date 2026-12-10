theory integer_divide_goal_check
  imports integer_divide_proof_auto integer_divide_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: integer_divide_goal.VC_Correct 
  by unfold_locales
    (rule integer_divide_goal_vc_proofs)+
end

end
