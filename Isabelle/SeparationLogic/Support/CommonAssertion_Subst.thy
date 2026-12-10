theory CommonAssertion_Subst
  imports CommonAssertion_Vector_Injection
begin

text \<open>Proof-state transformations for source subst_eqs. Every proposed
  residual obligation is checked by a kernel proof of its implication to the
  previous obligation. The checking solver never runs on the user's goal as a
  finishing tactic. No ambient simp rules or source locale laws are used.\<close>

ML_file "CommonAssertion_Subst.ML"

method_setup qcp_subst_eqs = \<open>Scan.succeed (fn _ =>
  Method.CONTEXT_METHOD (fn facts => Method.RUNTIME (fn (ctxt,st) =>
    if null facts then CommonAssertion_Subst.invoke (ctxt,st) |> Seq.map Seq.Result
    else error "subst_eqs: insert and bind chained facts before type-sensitive substitution")))\<close>

end
