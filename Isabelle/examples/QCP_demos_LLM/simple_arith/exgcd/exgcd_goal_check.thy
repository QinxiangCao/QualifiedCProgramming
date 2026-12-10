theory exgcd_goal_check
  imports exgcd_proof_auto exgcd_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: exgcd_goal.VC_Correct 
  by unfold_locales
    (rule exgcd_goal_vc_proofs)+
end

end
