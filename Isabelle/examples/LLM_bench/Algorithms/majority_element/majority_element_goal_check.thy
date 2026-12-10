theory majority_element_goal_check
  imports majority_element_proof_auto majority_element_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: majority_element_goal.VC_Correct 
  by unfold_locales
    (rule majority_element_goal_vc_proofs)+
end

end
