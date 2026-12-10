theory IntArray2D_goal_check
  imports IntArray2D_proof_auto IntArray2D_proof_manual "Strategy_array2.array2_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: IntArray2D_goal.VC_Correct 
  by unfold_locales
    (rule IntArray2D_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
