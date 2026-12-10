theory chars_goal_check
  imports chars_proof_auto chars_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: chars_goal.VC_Correct 
  by unfold_locales
    (rule chars_goal_vc_proofs)+
end

end
