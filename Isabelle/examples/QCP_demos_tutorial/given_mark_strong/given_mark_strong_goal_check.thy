theory given_mark_strong_goal_check
  imports given_mark_strong_proof_auto given_mark_strong_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: given_mark_strong_goal.VC_Correct 
  by unfold_locales
    (rule given_mark_strong_goal_vc_proofs)+
end

end
