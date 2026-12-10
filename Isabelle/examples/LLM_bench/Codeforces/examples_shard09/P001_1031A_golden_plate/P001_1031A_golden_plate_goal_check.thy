theory P001_1031A_golden_plate_goal_check
  imports P001_1031A_golden_plate_proof_auto P001_1031A_golden_plate_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P001_1031A_golden_plate_goal.VC_Correct 
  by unfold_locales
    (rule P001_1031A_golden_plate_goal_vc_proofs)+
end

end
