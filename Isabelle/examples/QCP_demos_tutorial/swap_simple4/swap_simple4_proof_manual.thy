theory swap_simple4_proof_manual
  imports swap_simple4_goal swap_simple4_proof_auto "Strategy_swap_simple4.swap_simple4_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: swap_simple4_goal.swap_simple4_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

end

end
