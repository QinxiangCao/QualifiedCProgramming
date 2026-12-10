theory climbing_stairs_goal_check
  imports climbing_stairs_proof_auto climbing_stairs_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: climbing_stairs_goal.VC_Correct 
  by unfold_locales
    (rule climbing_stairs_goal_vc_proofs)+
end

end
