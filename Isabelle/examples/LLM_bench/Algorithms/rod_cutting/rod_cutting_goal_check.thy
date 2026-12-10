theory rod_cutting_goal_check
  imports rod_cutting_proof_auto rod_cutting_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: rod_cutting_goal.VC_Correct 
  by unfold_locales
    (rule rod_cutting_goal_vc_proofs)+
end

end
