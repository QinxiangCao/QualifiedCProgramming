theory GraphFieldOneRead3D_goal_check
  imports GraphFieldOneRead3D_proof_auto GraphFieldOneRead3D_proof_manual "Strategy_array3.array3_strategy_proof" "Strategy_array2.array2_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: GraphFieldOneRead3D_goal.VC_Correct 
  by unfold_locales
    (rule GraphFieldOneRead3D_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
