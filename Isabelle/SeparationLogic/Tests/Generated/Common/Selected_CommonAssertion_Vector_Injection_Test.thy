theory Selected_CommonAssertion_Vector_Injection_Test
  imports Selected_CommonAssertion_Automation_Core_Test
begin

method_setup check_vector_sigma = \<open>Args.term -- Args.term >>
  (fn (sigma, head) => fn _ => Method.CONTEXT_METHOD (fn _ =>
    Method.RUNTIME (fn (ctxt,state) =>
      let
        val hyps = CommonAssertion_Vector_Origin.goal_hyps state;
        val ordinal = length hyps - 2;
        val _ = if nth hyps ordinal aconv HOLogic.mk_Trueprop sigma andalso
            List.last hyps aconv HOLogic.mk_Trueprop head then ()
          else error "vector injection ordered residual mismatch";
        val _ = (case CommonAssertion_Vector_Origin.origin ctxt state ordinal of
            CommonAssertion_Vector_Origin.Vector_Sigma => ()
          | _ => error "source sigma was lost or treated as product");
      in Seq.single (Seq.Result (ctxt,state)) end)))\<close>

method_setup check_no_vector_origin = \<open>Scan.succeed (fn _ =>
  Method.CONTEXT_METHOD (fn _ => Method.RUNTIME (fn (ctxt,state) =>
    let val hyps = CommonAssertion_Vector_Origin.goal_hyps state;
        val _ = List.app (fn i =>
          case CommonAssertion_Vector_Origin.origin ctxt state i of
            CommonAssertion_Vector_Origin.Unknown => ()
          | _ => error "stale or fabricated vector origin") (0 upto (length hyps - 1));
    in Seq.single (Seq.Result (ctxt,state)) end)))\<close>

lemma arbitrary_index_residual:
  fixes xs ys :: "'a list"
  assumes L: "vector_wf (Suc n) (a # xs)"
      and R: "vector_wf (Suc n) (b # ys)"
      and H: "[a # xs] = [b # ys]"
  shows "a = b"
  apply (qcp_vector_injection L R H)
  apply (check_vector_sigma "(n,xs)=(n,ys)" "a=b")
  apply (exact_state "a=b")
  by assumption

lemma length_one_residual:
  fixes xs ys :: "nat list"
  assumes L: "vector_wf (Suc 1) (a # xs)"
      and R: "vector_wf (Suc 1) (b # ys)"
      and H: "[a # xs] = [b # ys]"
  shows "a = b"
  apply (qcp_vector_injection L R H)
  apply (check_vector_sigma "(1::nat,xs)=(1,ys)" "a=b")
  by assumption

lemma plain_pair_has_no_source_identity:
  "(n::nat,xs::int list)=(n,ys) \<Longrightarrow> xs=ys"
  apply check_no_vector_origin
  by simp

lemma changed_state_invalidates_receipt:
  assumes L: "vector_wf (Suc n) (a # xs)"
      and R: "vector_wf (Suc n) (b # ys)"
      and H: "[a # xs] = [b # ys]"
  shows "a=b \<and> True"
  apply (qcp_vector_injection L R H)
  apply (check_vector_sigma "(n,xs)=(n,ys)" "a=b")
  apply (rule conjI)
  apply check_no_vector_origin
  apply assumption
  by (rule TrueI)

lemma source_sigma_carrier:
  "vector_wf (Suc n) (a # xs) \<Longrightarrow>
   soft_dependent_family.sigma_wf (\<lambda>k. {ys. vector_wf k ys}) (n,xs)"
  by (rule qcp_vector_sigma_wf, rule qcp_vector_tail_wf, assumption)

lemma invalid_index_rejected:
  "\<not> soft_dependent_family.sigma_wf
    (\<lambda>k. {ys::int list. vector_wf k ys}) (2,[0])"
  by (simp add: soft_dependent_family.sigma_wf_def vector_wf_def)

end
