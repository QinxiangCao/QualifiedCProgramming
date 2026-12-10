theory P045_569A_music_goal_check
  imports P045_569A_music_proof_auto P045_569A_music_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P045_569A_music_goal.VC_Correct 
  by unfold_locales
    (rule P045_569A_music_goal_vc_proofs)+
end

end
