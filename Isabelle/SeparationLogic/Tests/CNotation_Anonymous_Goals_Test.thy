theory CNotation_Anonymous_Goals_Test imports "SimpleC_SL.CNotation" begin

text \<open>Source notation patterns under an arbitrary program environment.
  Replacing a typed expression by its evaluated address inside a field context
  requires preserving its object type. There is no generic field inverse.\<close>

context CEnv opening simplec_c_notation
begin

lemma source_goal_nested_arrow_to_dot:
  "&(&(p # ''TaskCB'' ->ₛ ''pend_list'') ->ₛ ''pstPrev'') =
    &(p # ''TaskCB'' ->ₛ ''pend_list'' .ₛ ''pstPrev'')"
  by (rule sym, rule addr_of_arrow_field)

lemma source_goal_dot_to_nested_arrow:
  "&(p # ''TaskCB'' ->ₛ ''pend_list'' .ₛ ''pstPrev'') =
    &(&(p # ''TaskCB'' ->ₛ ''pend_list'') ->ₛ ''pstPrev'')"
  by (rule addr_of_arrow_field)

lemma source_goal_array_left_multiply:
  assumes size: "sizeof(''TaskCB'') = n"
  shows "let q = p + 10 * n in
    &(q # ''TaskCB'' ->ₛ ''pend_list'') =
    &((p # ''TaskCB'' + 10) ->ₛ ''pend_list'')"
  apply (simp only: Let_def)
  using size by (simp add: eval_addr_expr_addr_of eval_lvalue_expr_arrow_field
    eval_addr_expr_const const_array_pi rvalue_expr_type_with_env_def mult.commute)

lemma source_goal_array_right_multiply:
  assumes size: "sizeof(''TaskCB'') = n"
  shows "let q = p + n * 10 in
    &(q # ''TaskCB'' ->ₛ ''pend_list'') =
    &((p # ''TaskCB'' + 10) ->ₛ ''pend_list'')"
  apply (simp only: Let_def)
  using size by (simp add: eval_addr_expr_addr_of eval_lvalue_expr_arrow_field
    eval_addr_expr_const const_array_pi rvalue_expr_type_with_env_def mult.commute)

lemma source_goal_evaluated_variable:
  assumes type: "variable_type ''x'' = COT_base (FET_alias ''LOS_TaskCB'')"
  shows "let q = variable_address ''x'' in
    &(q # ''LOS_TaskCB'' ->ₛ ''pend_list'') = &(&(''x'') ->ₛ ''pend_list'')"
  using type by (simp add: Let_def eval_addr_expr_addr_of eval_lvalue_expr_arrow_field
    eval_lvalue_expr_var eval_addr_expr_const rvalue_expr_type_with_env_def lvalue_expr_type_with_env_def)

end
end
