theory P011_460A_vasya_and_socks_goal_check
  imports P011_460A_vasya_and_socks_proof_auto P011_460A_vasya_and_socks_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P011_460A_vasya_and_socks_goal.VC_Correct 
  by unfold_locales
    (rule P011_460A_vasya_and_socks_goal_vc_proofs)+
end

end
