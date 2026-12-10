theory CharPtrArray2D_goal_check
  imports CharPtrArray2D_proof_auto CharPtrArray2D_proof_manual "Strategy_ptr_array2.ptr_array2_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: CharPtrArray2D_goal.VC_Correct 
  by unfold_locales
    (rule CharPtrArray2D_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
