theory IntPtrArray2D_goal_check
  imports IntPtrArray2D_proof_auto IntPtrArray2D_proof_manual "Strategy_int_ptr_array2.int_ptr_array2_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: IntPtrArray2D_goal.VC_Correct 
  by unfold_locales
    (rule IntPtrArray2D_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
