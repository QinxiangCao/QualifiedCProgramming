theory Selected_CommonAssertion_Subst_Test
  imports "SimpleC_SL.CommonAssertion_Subst"
begin



ML \<open>
local
  open CommonAssertion_Subst;
  val ctxt = @{context};
  fun check label origins initial_prop expected =
    let
      val initial = Goal.init (Thm.cterm_of ctxt initial_prop);
      val result = (case Seq.pull (run_inner ctxt origins initial) of
          SOME (st,_) => st | NONE => error (label ^ ": failed"));
      val _ = case expected of
          NONE => if Thm.nprems_of result=0 then () else error (label ^ ": not closed")
        | SOME wanted => if Thm.nprems_of result=1 andalso proposition result aconv wanted
            then () else error (label ^ ": wrong residual " ^
              XML.content_of (YXML.parse_body (Syntax.string_of_term ctxt (Thm.full_prop_of result))));
      val _ = if null (Thm.hyps_of result) andalso null ((Thm_Deps.all_oracles o map (Thm.transfer @{theory})) [result])
        then () else error (label ^ ": unchecked proof dependency");
    in () end;
  fun reject label origins initial_prop fragment =
    let val st = Goal.init (Thm.cterm_of ctxt initial_prop);
        val outcome = Exn.capture (fn () => Seq.pull (run_inner ctxt origins st)) ();
    in case outcome of Exn.Exn (ERROR msg) =>
        if String.isSubstring fragment msg then () else error (label ^ ": wrong rejection " ^ msg)
      | _ => error (label ^ ": expected rejection became success") end;
in
  val _ = check "variable" [Unknown]
    @{prop "(x::nat)=y \<Longrightarrow> x=y"} (SOME @{prop "(y::nat)=y"});
  val _ = check "no arithmetic" [] @{prop "(x::nat)+0=x"} (SOME @{prop "(x::nat)+0=x"});
  val _ = check "no conjunction elimination" [Unknown]
    @{prop "P \<and> Q \<Longrightarrow> P \<and> Q"} (SOME @{prop "P \<and> Q \<Longrightarrow> P \<and> Q"});
  val _ = check "reflexive hypothesis retained" [Unknown]
    @{prop "(x::nat)=x \<Longrightarrow> True"} (SOME @{prop "(x::nat)=x \<Longrightarrow> True"});
  val _ = check "list" [Source_List Source_Nat]
    @{prop "(a::nat)#xs=b#ys \<Longrightarrow> a=b \<and> xs=ys"}
    (SOME @{prop "(b::nat)=b \<and> (ys::nat list)=ys"});
  val _ = check "nested bool clash is retained" [Source_List (Source_Option Source_Bool)]
    @{prop "[Some True]=[Some False] \<Longrightarrow> False"}
    (SOME @{prop "True=False \<Longrightarrow> False"});
  val _ = check "option clash" [Source_Option Source_Nat]
    @{prop "None=Some (a::nat) \<Longrightarrow> False"} NONE;
  val _ = check "ordered nested equalities" [Source_List Source_Nat]
    @{prop "((a::nat)+1)#(a+2)#xs=(b+1)#(b+2)#ys \<Longrightarrow> True"}
    (SOME @{prop "(a::nat)+2=b+2 \<Longrightarrow> a+1=b+1 \<Longrightarrow> True"});
  val _ = check "vector tail is not a source product"
    [Unknown,Unknown,Source_List (Source_Vector (@{term "Suc n"},Source_Nat))]
    @{prop "vector_wf (Suc n) ((a::nat)#xs) \<Longrightarrow>
      vector_wf (Suc n) (b#ys) \<Longrightarrow> [a#xs]=[b#ys] \<Longrightarrow> a=b"}
    (SOME @{prop "vector_wf (Suc n) ((b::nat)#xs) \<Longrightarrow>
      vector_wf (Suc n) (b#ys) \<Longrightarrow> (n,xs)=(n,ys) \<Longrightarrow> b=b"});
  val _ = check "standalone Vector is not injected"
    [Source_Vector (@{term "2::nat"},Source_Nat)]
    @{prop "[(a::nat),b]=[c,d] \<Longrightarrow> a=c"}
    (SOME @{prop "[(a::nat),b]=[c,d] \<Longrightarrow> a=c"});
  val _ = check "standalone string is not injected" [Source_String]
    @{prop "(a::char)#xs=b#ys \<Longrightarrow> a=b"}
    (SOME @{prop "(a::char)#xs=b#ys \<Longrightarrow> a=b"});
  val _ = reject "unknown origin" [Unknown]
    @{prop "(a::nat)#xs=b#ys \<Longrightarrow> a=b"} "missing source type origin";
  val _ = reject "incompatible origin" [Source_Option Source_Nat]
    @{prop "(a::nat)#xs=b#ys \<Longrightarrow> a=b"} "type binding mismatch";
  val quantified = Goal.init (Thm.cterm_of ctxt
    @{prop "\<And>(n::nat) (a::nat) b xs ys. vector_wf (Suc n) (a#xs) \<Longrightarrow>
      vector_wf (Suc n) (b#ys) \<Longrightarrow> a#xs=b#ys \<Longrightarrow> a=b"});
  val quantified_context = bind "source-fixture:quantified-vector-noop"
    [Unknown,Unknown,Source_Vector (@{const Suc} $ Bound 4,Source_Nat)] ctxt quantified;
  val SOME (first,_) = Seq.pull (invoke (quantified_context,quantified));
  val SOME ((_,second),_) = Seq.pull (invoke first);
  val _ = if Thm.eq_thm (quantified,second) then () else error "quantified Vector no-op lost provenance";
end;
\<close>

method_setup subst_exact_goal = \<open>Args.term >> (fn expected => fn _ =>
  Method.CONTEXT_METHOD (fn _ => Method.RUNTIME (fn (ctxt,st) =>
    if CommonAssertion_Subst.conclusion st aconv HOLogic.mk_Trueprop expected
    then Seq.single (Seq.Result (ctxt,st)) else error "subst method changed residual goal")))\<close>
method_setup subst_exact_hyp = \<open>Args.term >> (fn expected => fn _ =>
  Method.CONTEXT_METHOD (fn _ => Method.RUNTIME (fn (ctxt,st) =>
    if member (op aconv) (CommonAssertion_Subst.hyps st) (HOLogic.mk_Trueprop expected)
    then Seq.single (Seq.Result (ctxt,st)) else error "subst method changed residual hypothesis")))\<close>

lemma scalar_method:
  "(x::nat)=y \<Longrightarrow> x=y"
  apply qcp_subst_eqs
  apply (subst_exact_goal "(y::nat)=y")
  by (rule refl)

text \<open>The explicit binding below belongs to the paired source fixture.
  It exercises the provenance-consuming API, not automatic reconstruction of
  source type identity from an arbitrary HOL list.\<close>
ML_file "Selected_Common_Subst_Source_Fixture.ML"
method_setup subst_list_fixture_binding = \<open>Scan.succeed (fn _ =>
  Method.CONTEXT_METHOD (fn _ => Method.RUNTIME (fn (ctxt,st) =>
    Seq.single (Seq.Result (Subst_Source_Fixture.bind_list ctxt st,st)))))\<close>

lemma list_pipeline_method:
  "(a::nat)#xs=b#ys \<Longrightarrow> a=b \<and> xs=ys"
  apply subst_list_fixture_binding
  apply qcp_subst_eqs
  apply (subst_exact_goal "(b::nat)=b \<and> (ys::nat list)=ys")
  by (rule conjI; rule refl)

lemma vector_pipeline_method:
  assumes L: "vector_wf (Suc n) ((a::nat)#xs)"
      and R: "vector_wf (Suc n) (b#ys)"
      and H: "[a#xs]=[b#ys]"
  shows "a=b"
  apply (qcp_vector_injection L R H)
  apply qcp_subst_eqs
  apply (subst_exact_goal "(b::nat)=b")
  apply (subst_exact_hyp "(n,xs)=(n,ys)")
  by (rule refl)

end
