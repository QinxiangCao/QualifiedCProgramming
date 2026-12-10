theory multiinv_examples_proof_manual
  imports multiinv_examples_goal multiinv_examples_proof_auto
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: multiinv_examples_goal.multiinv_examples_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

end

end
