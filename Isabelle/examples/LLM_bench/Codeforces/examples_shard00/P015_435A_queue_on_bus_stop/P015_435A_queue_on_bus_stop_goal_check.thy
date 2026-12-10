theory P015_435A_queue_on_bus_stop_goal_check
  imports P015_435A_queue_on_bus_stop_proof_auto P015_435A_queue_on_bus_stop_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P015_435A_queue_on_bus_stop_goal.VC_Correct 
  by unfold_locales
    (rule P015_435A_queue_on_bus_stop_goal_vc_proofs)+
end

end
