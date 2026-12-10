theory P015_2051C_preparing_for_the_exam_goal_check
  imports P015_2051C_preparing_for_the_exam_proof_auto P015_2051C_preparing_for_the_exam_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P015_2051C_preparing_for_the_exam_goal.VC_Correct 
  by unfold_locales
    (rule P015_2051C_preparing_for_the_exam_goal_vc_proofs)+
end

end
