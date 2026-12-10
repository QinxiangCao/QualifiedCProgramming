theory CommonAssertion_Vector_Injection
  imports "AUXLib.EqDec"
begin

text \<open>Proof-only adapter for the observed nested Vector injection in
  CommonAssertion.subst_eqs. This is not a general CIC injection implementation
  and is not a primary target of a Rocq declaration. The public subst_eqs is
  not switched by this support theory. Index validity is representation evidence,
  not a new locale law. The pair below represents source sigT, not source prod.\<close>

lemma qcp_vector_tail_wf:
  "vector_wf (Suc n) (a # xs) \<Longrightarrow> vector_wf n xs"
  by (simp only: vector_wf_def length_Cons Suc_inject)

lemma qcp_vector_sigma_wf:
  "vector_wf n xs \<Longrightarrow>
   soft_dependent_family.sigma_wf (\<lambda>k. {ys. vector_wf k ys}) (n, xs)"
  by (simp only: soft_dependent_family.sigma_wf_def fst_conv snd_conv mem_Collect_eq)

lemma qcp_vector_cons_injection:
  assumes "vector_wf (Suc n) (a # xs)"
    "vector_wf (Suc n) (b # ys)"
    "[a # xs] = [b # ys]"
  shows "((n, xs) = (n, ys) \<Longrightarrow> a = b \<Longrightarrow> P) \<Longrightarrow> P"
  using assms by auto

ML \<open>
(* This guard is deliberately before any execution: removing a representation
   guard can leave a mathematically provable but source-invalid adapter. *)
val _ = if Thm.nprems_of @{thm qcp_vector_cons_injection} = 4 then ()
  else error "vector injection guard budget changed";

structure CommonAssertion_Vector_Origin =
struct
  datatype origin = Unknown | Vector_Sigma | Ordinary_Product;
  type receipt = {state: thm, ordinal: int, proposition: term,
    left_validity: thm, right_validity: thm};
  structure Data = Proof_Data
  (
    type T = receipt option;
    fun init _ = NONE;
  );

  (* Exact proof-state binding is intentionally conservative: an unrelated
     method invalidates this receipt. No fallback based on the HOL pair type. *)
  fun origin ctxt state ordinal =
    (case Data.get ctxt of
      NONE => Unknown
    | SOME entry =>
        if #ordinal entry = ordinal andalso Thm.eq_thm (#state entry, state)
        then Vector_Sigma else Unknown);

  fun goal_hyps state =
    Logic.strip_assums_hyp (Thm.term_of (Thm.cprem_of state 1));

  fun apply_bridge left right equality ctxt state =
    let
      val rule = @{thm qcp_vector_cons_injection} OF [left, right, equality];
      val left_validity = left RS @{thm qcp_vector_tail_wf};
      val right_validity = right RS @{thm qcp_vector_tail_wf};
      fun certify result =
        let
          val hyps = goal_hyps result;
          val ordinal = length hyps - 2;
          val proposition = nth hyps ordinal;
          val (lhs, rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop proposition);
          val (index, xs) = HOLogic.dest_prod lhs;
          val (index', ys) = HOLogic.dest_prod rhs;
          fun valid x th =
            (case strip_comb (HOLogic.dest_Trueprop (Thm.prop_of th)) of
              (Const (name,_), [k,z]) => name = @{const_name vector_wf}
                andalso k aconv index andalso z aconv x
            | _ => false);
          val _ = if index aconv index' andalso valid xs left_validity
              andalso valid ys right_validity then ()
            else error "vector sigma index or validity mismatch";
          val entry = {state=result, ordinal=ordinal, proposition=proposition,
            left_validity=left_validity, right_validity=right_validity};
        in (Data.put (SOME entry) ctxt, result) end;
    in Seq.map certify (resolve_tac ctxt [rule] 1 state) end;
end;
\<close>

text \<open>Support entry requiring three actual kernel facts: validity of each
  cons vector and equality of the singleton lists. Not a source public method,
  not a user-supplied type-label registration command. The source-template
  correspondence is tested separately in check_subst_source.py.\<close>
method_setup qcp_vector_injection = \<open>
  Attrib.thm -- Attrib.thm -- Attrib.thm >> (fn ((left,right),equality) => fn _ =>
    Method.CONTEXT_METHOD (fn _ => Method.RUNTIME (fn (ctxt,state) =>
      CommonAssertion_Vector_Origin.apply_bridge left right equality ctxt state
      |> Seq.map Seq.Result)))
\<close>

end
