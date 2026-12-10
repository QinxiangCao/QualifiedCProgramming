theory maximum_subarray_goal_check
  imports maximum_subarray_proof_auto maximum_subarray_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: maximum_subarray_goal.VC_Correct 
  by unfold_locales
    (rule maximum_subarray_goal_vc_proofs)+
end

end
