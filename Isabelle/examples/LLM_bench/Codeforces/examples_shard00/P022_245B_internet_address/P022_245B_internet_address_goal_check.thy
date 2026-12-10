theory P022_245B_internet_address_goal_check
  imports P022_245B_internet_address_proof_auto P022_245B_internet_address_proof_manual "Strategy_string.string_strategy_proof"
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P022_245B_internet_address_goal.VC_Correct 
  by unfold_locales
    (rule P022_245B_internet_address_goal_vc_proofs | rule qcp_strategy_proofs)+
end

end
