theory P057_1355C_count_triangles_goal_check
  imports P057_1355C_count_triangles_proof_auto P057_1355C_count_triangles_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P057_1355C_count_triangles_goal.VC_Correct 
  by unfold_locales
    (rule P057_1355C_count_triangles_goal_vc_proofs)+
end

end
