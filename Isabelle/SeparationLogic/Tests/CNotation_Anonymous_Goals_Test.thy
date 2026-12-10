theory CNotation_Anonymous_Goals_Test imports "SimpleC_SL.CNotation" begin

text \<open>Named target tests for the five proved source anonymous Goals that
  do not use the excluded inverse axiom. Aborted parser Goals are not theorems.\<close>

context TestNotations_Internal opening simplec_c_notation
begin

lemma source_goal_nested_arrow_to_dot:
  "&(&(p # ''TaskCB'' ->ₛ ''pend_list'') ->ₛ ''pstPrev'') =
    &(p # ''TaskCB'' ->ₛ ''pend_list'' .ₛ ''pstPrev'')"
  by (rule sym, rule eval_addr_expr_congr[proper_rule], rule addr_of_arrow_field)

lemma source_goal_dot_to_nested_arrow:
  "&(p # ''TaskCB'' ->ₛ ''pend_list'' .ₛ ''pstPrev'') =
    &(&(p # ''TaskCB'' ->ₛ ''pend_list'') ->ₛ ''pstPrev'')"
  by (rule eval_addr_expr_congr[proper_rule], rule addr_of_arrow_field)

lemma source_goal_array_left_multiply:
  "let q = p + 10 * sizeof(''TaskCB'') in
    &(q # ''TaskCB'' ->ₛ ''pend_list'') =
    &((p # ''TaskCB'' + 10) ->ₛ ''pend_list'')"
  apply (simp only: Let_def)
  apply const_array_simpl
  apply (rule refl)
  done

lemma source_goal_array_right_multiply:
  "let q = p + sizeof(''TaskCB'') * 10 in
    &(q # ''TaskCB'' ->ₛ ''pend_list'') =
    &((p # ''TaskCB'' + 10) ->ₛ ''pend_list'')"
  apply (simp only: Let_def)
  apply const_array_simpl
  apply (rule refl)
  done

lemma source_goal_evaluated_variable:
  "let q = eval_addr_expr (RE_addr_of (LE_var ''x'')) in
    &(q # ''LOS_TaskCB'' ->ₛ ''pend_list'') = &(&(''x'') ->ₛ ''pend_list'')"
  apply (simp only: Let_def)
  apply csimpl
  apply (rule refl)
  done

end
end
