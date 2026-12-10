theory branch_destruct_proof_manual
  imports branch_destruct_goal branch_destruct_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: branch_destruct_goal.branch_destruct_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

end

end
