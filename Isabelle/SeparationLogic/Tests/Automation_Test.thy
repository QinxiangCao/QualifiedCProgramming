theory Automation_Test
  imports
    SimpleC_SL.Assertion
    SimpleC_SL.CompCert_Coqlib
    SimpleC_SL.Idents
    SimpleC_SL.VMap
    SimpleC_SL.int_auto
    SimpleC_SL.SetElement
    SimpleC_SL.SetsDomain
    SimpleC_SL.SetProd
    SimpleC_SL.RelsDomain
begin

ML \<open>
structure QCP_SimpleC_Search_Observations =
struct
  type observation = {
    stable_key: string,
    branch_order: string list,
    normalized_subgoals: string list,
    sequence_digest: string
  };

  val observations = Synchronized.var "qcp-simplec-search-observations"
    (Symtab.empty: observation Symtab.table);

  fun plain_text text =
    if YXML.detect text then XML.content_of (YXML.parse_body text) else text;

  fun normalize_subgoal ctxt term =
    term
    |> Envir.beta_eta_contract
    |> Term_Subst.zero_var_indexes
    |> Syntax.string_of_term ctxt
    |> plain_text;

  fun parse_branch_order specification =
    if specification = "-" then []
    else String.tokens (fn character => character = #",") specification;

  fun make_observation ctxt stable_key branch_specification state =
    let
      val subgoals = map (normalize_subgoal ctxt) (Thm.prems_of state);
      val branch_order = parse_branch_order branch_specification;
      val _ =
        if length branch_order = length subgoals then ()
        else error (stable_key ^ ": expected " ^ string_of_int (length branch_order) ^
          " residual branches but the method produced " ^
          string_of_int (length subgoals));
      val digest =
        map2 (fn branch => fn subgoal => branch ^ "\030" ^ subgoal)
          branch_order subgoals
        |> space_implode "\031" |> SHA1.digest |> SHA1.rep;
    in
      {stable_key = stable_key, branch_order = branch_order,
       normalized_subgoals = subgoals,
       sequence_digest = digest}
    end;

  fun same_observation
      ({branch_order = left_order, normalized_subgoals = left,
        sequence_digest = left_digest, ...}: observation)
      ({branch_order = right_order, normalized_subgoals = right,
        sequence_digest = right_digest, ...}: observation) =
    left_order = right_order andalso left = right andalso left_digest = right_digest;

  fun record observation =
    Synchronized.change observations (fn table =>
      let val key = #stable_key observation in
        (case Symtab.lookup table key of
          NONE => Symtab.update (key, observation) table
        | SOME prior =>
            if same_observation prior observation then table
            else error (key ^ ": search method produced a non-deterministic subgoal sequence"))
      end);

  fun entries () = Synchronized.value observations |> Symtab.dest |> map #2;
end
\<close>

method_setup qcp_observe_search = \<open>
  Scan.lift (Args.name -- Args.name) -- Method.text_closure >>
    (fn ((stable_key, branch_specification), method_text) =>
    fn ctxt => fn facts => fn state =>
      Method.evaluate_runtime method_text ctxt facts state
      |> Seq.map (fn result =>
          (case result of
            Seq.Result (ctxt', theorem) =>
              (QCP_SimpleC_Search_Observations.record
                 (QCP_SimpleC_Search_Observations.make_observation
                   ctxt' stable_key branch_specification theorem);
               result)
          | Seq.Error _ => result)))
\<close>

lemma intros_smoke: "P \<and> Q \<Longrightarrow> Q \<and> P"
  by (Intros; auto)

lemma exists_smoke: "\<exists>x :: int. x = 3"
  by (Exists "(3::int)"; simp)

context SL
begin

lemma split_smoke:
  assumes "assertion_model.GammaD1 P R"
    and "assertion_model.GammaD1 Q R"
  shows "assertion_model.GammaD1 (assertion_model.orpL P Q) R"
  by (Split; fact)

lemma entailer_smoke:
  "assertion_model.GammaD1
    (assertion_model.andpL (assertion_model.coq_prop_L P) X)
    (assertion_model.coq_prop_L P)"
  by entailer

lemma typed_exists_is_stable: "\<exists>x :: int. x = -2"
  by (Exists "(-2::int)"; simp)

text \<open>
  These source-shaped fixtures check observable results and subgoal order.
  They do not claim that Isabelle follows the internal Ltac execution trace.
\<close>

lemma automation_left_source_shape:
  assumes "assertion_model.GammaD1 P Q"
  shows "assertion_model.GammaD1 P (assertion_model.orpL Q R)"
  by (Left; fact)

lemma automation_right_source_shape:
  assumes "assertion_model.GammaD1 P R"
  shows "assertion_model.GammaD1 P (assertion_model.orpL Q R)"
  by (Right; fact)

lemma automation_reflexive_entailment:
  "assertion_model.GammaD1 P P"
  by derivable1_refl_tac

lemma automation_sep_apply:
  assumes pq: "assertion_model.GammaD1 P Q"
    and qr: "assertion_model.GammaD1 Q R"
  shows "assertion_model.GammaD1 P R"
  by (qcp_observe_search
        "SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::sep_apply#1"
        "continuation"
        \<open>sep_apply rule: pq\<close>; rule qr)

lemma automation_prop_apply:
  assumes pq: "assertion_model.GammaD1 P Q"
    and qr: "assertion_model.GammaD1 Q R"
  shows "assertion_model.GammaD1 P R"
  by (qcp_observe_search
        "SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::prop_apply#1"
        "continuation"
        \<open>prop_apply rule: pq\<close>; rule qr)

lemma automation_sep_apply_left:
  assumes pq: "assertion_model.GammaD1 P Q"
  shows "assertion_model.GammaD1
    (assertion_model.sepconL P R) (assertion_model.sepconL Q R)"
  by (qcp_observe_search
        "SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::sep_apply_left#1"
        "-"
        \<open>sep_apply_left rule: pq\<close>)

lemma automation_sep_apply_right:
  assumes pq: "assertion_model.GammaD1 P Q"
  shows "assertion_model.GammaD1
    (assertion_model.sepconL R P) (assertion_model.sepconL R Q)"
  by (qcp_observe_search
        "SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::sep_apply_right#1"
        "-"
        \<open>sep_apply_right rule: pq\<close>)

lemma automation_apply_sepcon_adjoint:
  assumes "assertion_model.GammaD1 (assertion_model.sepconL P Q) R"
  shows "assertion_model.GammaD1 P (assertion_model.wandL Q R)"
  by (apply_sepcon_adjoint; fact)

lemma automation_wand_elim:
  assumes "assertion_model.GammaD1 (assertion_model.sepconL P Q) R"
  shows "assertion_model.GammaD1 P (assertion_model.wandL Q R)"
  by (qcp_observe_search
        "SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::wand_elim#1"
        "continuation"
        \<open>wand_elim\<close>; fact)

lemma automation_dump_pre_spatial:
  assumes P
  shows "assertion_model.GammaD1 X (assertion_model.coq_prop_L P)"
  by (dump_pre_spatial; fact)

lemma automation_split_pure_spatial:
  assumes spatial: "assertion_model.GammaD1 X S"
    and pure: "assertion_model.GammaD1 X (assertion_model.coq_prop_L P)"
  shows "assertion_model.GammaD1 X
    (assertion_model.andpL (assertion_model.coq_prop_L P) S)"
  by (qcp_observe_search
        "SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::split_pure_spatial#1"
        "spatial,pure"
        \<open>split_pure_spatial\<close>; fact)

lemma automation_split_pures:
  assumes left: "assertion_model.GammaD1 X P"
    and right: "assertion_model.GammaD1 X Q"
  shows "assertion_model.GammaD1 X (assertion_model.andpL P Q)"
  by (qcp_observe_search
        "SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::split_pures#1"
        "left,right"
        \<open>split_pures\<close>; fact)

lemma automation_andp_cancel:
  "assertion_model.GammaD1 (assertion_model.andpL P Q) P"
  by andp_cancel

lemma automation_andp_lift:
  "assertion_model.GammaD1 (assertion_model.andpL P Q)
    (assertion_model.andpL Q P)"
  by (qcp_observe_search
        "SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::andp_lift#1"
        "continuation"
        \<open>andp_lift P\<close>; entailer)

lemma automation_sepcon_assoc_change:
  "assertion_model.GammaD1
    (assertion_model.sepconL P (assertion_model.sepconL Q R))
    (assertion_model.sepconL (assertion_model.sepconL P Q) R)"
  by (sepcon_assoc_change; entailer)

lemma automation_pre_process:
  "assertion_model.GammaD1
    (assertion_model.andpL (assertion_model.coq_prop_L P) X)
    (assertion_model.coq_prop_L P)"
  by pre_process

lemma automation_aggressive_pre_process:
  "assertion_model.GammaD1
    (assertion_model.andpL (assertion_model.coq_prop_L P) X)
    (assertion_model.coq_prop_L P)"
  by (qcp_observe_search
        "SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::aggressive_pre_process#1"
        "-"
        \<open>aggressive_pre_process\<close>)

lemma automation_pre_process_pure:
  "assertion_model.GammaD1
    (assertion_model.andpL (assertion_model.coq_prop_L P) X)
    (assertion_model.coq_prop_L P)"
  by (pre_process_pure; auto)

lemma automation_simpl_entail:
  "assertion_model.GammaD1
    (assertion_model.andpL (assertion_model.coq_prop_L P) X)
    (assertion_model.coq_prop_L P)"
  by simpl_entail

lemma automation_entailer_with:
  "assertion_model.GammaD1
    (assertion_model.andpL (assertion_model.coq_prop_L P) X)
    (assertion_model.coq_prop_L P)"
  by (entailer_with \<open>presburger\<close>)

lemma automation_asrt_simpl_pure:
  "assertion_model.GammaD1
    (assertion_model.andpL (assertion_model.coq_prop_L P) X)
    (assertion_model.coq_prop_L P)"
  by (asrt_simpl_pure; auto)

end

context simple_c_separation_logic
begin

lemma automation_elim_emp:
  "derivable1 (sepcon emp P) P"
  by elim_emp

end


context SL
begin

lemma automation_Intros_R: "P \<Longrightarrow> P"
  by Intros_R

lemma automation_Unfold:
  "assertion_model.GammaD1 P P"
  by (Unfold; auto)

lemma automation_prop_apply_p:
  assumes pq: "assertion_model.GammaD1 P Q"
    and qr: "assertion_model.GammaD1 Q R"
  shows "assertion_model.GammaD1 P R"
  by (qcp_observe_search
        "SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::prop_apply_p#1"
        "continuation"
        \<open>prop_apply_p rule: pq\<close>; rule qr)

lemma automation_sep_lift_L:
  "assertion_model.GammaD1
    (assertion_model.sepconL P (assertion_model.sepconL Q R))
    (assertion_model.sepconL (assertion_model.sepconL P Q) R)"
  by (qcp_observe_search
        "SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::sep_lift_L#1"
        "-"
        \<open>sep_lift_L "[P,Q]"\<close>)

lemma automation_split_pure_and_solve:
  assumes P Q
  shows "assertion_model.GammaD1 X
    (assertion_model.andpL
      (assertion_model.coq_prop_L P) (assertion_model.coq_prop_L Q))"
  by (qcp_observe_search
        "SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::split_pure_and_solve#1"
        "-"
        \<open>split_pure_and_solve\<close>)

lemma automation_goal_apply:
  assumes pq: "assertion_model.GammaD1 P Q"
  shows "assertion_model.GammaD1
    (assertion_model.sepconL P R) (assertion_model.sepconL Q R)"
  by (qcp_observe_search
        "SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::Goal_apply#1"
        "-"
        \<open>Goal_apply rule: pq\<close>)

lemma automation_subst_eqs:
  assumes "x = y" "Some x = Some z"
  shows "y = z"
  using assms by subst_eqs

lemma automation_compcert_inv:
  assumes H: "Some x = Some y"
  shows "x = y"
  by (CompCert_Coqlib.inv H: H)

lemma automation_compcert_predSpec:
  assumes spec: "pred x y \<longleftrightarrow> P"
  shows "if pred x y then P else \<not> P"
  by (qcp_observe_search
        "compcert_lib/Coqlib.v::<top>::Ltac::predSpec#1"
        "predicate-true,predicate-false"
        \<open>CompCert_Coqlib.predSpec pred x y predspec: spec\<close>;
      simp_all)

lemma automation_compcert_decEq: "f (x::int) = f x"
  by (qcp_observe_search
        "compcert_lib/Coqlib.v::<top>::Ltac::decEq#1"
        "argument-equality"
        \<open>CompCert_Coqlib.decEq\<close>;
      simp)

lemma automation_compcert_exploit:
  assumes implication: "P \<longrightarrow> Q" and P
  shows Q
  by (qcp_observe_search
        "compcert_lib/Coqlib.v::<top>::Ltac::exploit#1"
        "premise"
        \<open>CompCert_Coqlib.exploit rule_fact: implication\<close>;
      fact)

lemma automation_compcert_extlia:
  assumes "x \<le> y" "y < z"
  shows "x < (z::int)"
  using assms by CompCert_Coqlib.extlia

lemma automation_var_destruct:
  "var_eqb (x::var) y \<or> \<not> var_eqb x y"
  by (var_destruct x y; auto)

lemma automation_vmap_inv:
  assumes H: "Some x = Some y"
  shows "x = y"
  by (VMap.inv H: H)

lemma automation_int_auto:
  assumes "x \<le> y" "y \<le> z"
  shows "x \<le> (z::int)"
  using assms by int_auto

lemma automation_unsigned_range:
  "0 \<le> (3::int)"
  by unsigned_range

lemma automation_mem_destruct:
  assumes H: "\<exists>x :: int. P x \<and> (Q x \<or> R x)"
  shows "(\<exists>x. Q x \<and> P x) \<or> (\<exists>x. R x \<and> P x)"
  by (qcp_observe_search
        "SeparationLogic/Mem.v::<top>::Ltac::my_destruct#1"
        "left,right"
        \<open>my_destruct H: H\<close>;
      blast)

lemma automation_mem_empty:
  assumes "mem_empty m"
  shows "m = empty_mem"
  using assms by solve_empmem

end

context c_notation_source_contract_Internal
begin

lemma automation_csimpl:
  "rvalue_expr_equiv (RE_const (eval_addr_expr e) t) e"
  by csimpl

end

context DerivedPredSig_Internal
begin

lemma automation_poly_store_unfold:
  "typed_poly_store FET_bool x (FETV_Z v) = store_bool x v"
  by poly_store_unfold

end

context CArchSig
begin

lemma automation_unfold_arch: "ptr_size_Z = int ptr_size"
  by unfold_arch

lemma automation_fold_arch: "int ptr_size = ptr_size_Z"
  by fold_arch

lemma automation_solve_arch: "0 < ptr_size_Z"
  by solve_arch

end

lemma automation_rels_simplify:
  "destruct_into_unnames_pred (x::int) y"
  by RelsDomain.SIMPLIFY_TAC

lemma automation_rels_pattern:
  "destruct_into_unnames_pred (x::int) y"
  by RelsDomain.PATTERN1_INNER_TAC

lemma automation_marker_wrapper:
  "MarkerWrapper2 (\<lambda>(a::int) b c. a + b + c) 1 2 3 = 6"
  by RelsDomain.add_MarkerWrapper_rec

lemma automation_setprod:
  "SetProd.prod f l r x y = f (l x) (r y)"
  by SetProd.any_prod

lemma automation_setelement:
  "In (Derived_SETS_ELE se) = In_aux se"
  by SetElement.SETS_ELE_In_simplify_rec

lemma automation_setelement_hypothesis:
  assumes H: "In (Derived_SETS_ELE se) e X"
  shows "In_aux se e X"
  by (SetElement.unfold_In_in_hypo_tac H: H)

lemma automation_setelement_goal:
  "In (Derived_SETS_ELE se) e X = In_aux se e X"
  by SetElement.unfold_In_in_goal_tac

context SETS
begin

lemma automation_sets_goal: "lift_full x = full"
  by SetsDomain.unfold_SETS_in_goal_tac

end

lemma automation_rels_induction_1n:
  assumes H: "rtranclp R x y"
  shows True
  by (RelsDomain.induction_1n H: H; simp)

lemma automation_rels_induction_n1:
  assumes H: "rtranclp R x y"
  shows True
  by (RelsDomain.induction_n1 H: H; simp)

ML_val \<open>
  fun expect_term_failure label thunk =
    let val failed =
      (thunk (); false)
      handle TERM _ => true | TYPE _ => true | ERROR _ => true
    in if failed then () else error (label ^ ": unexpectedly accepted the failure vector") end;
  fun identity_transform _ term = term;

  val application = @{term "(f :: int \<Rightarrow> int \<Rightarrow> int) x y"};
  val expected_head = @{term "f :: int \<Rightarrow> int \<Rightarrow> int"};
  val _ =
    if QCP_CommonAssertion_Automation.get_head application aconv expected_head
    then () else error "CommonAssertion.get_head returned a non-head term";

  val relation_input = @{term "destruct_into_unnames_pred (1 :: int) 2"};
  val relation_result = QCP_RelsDomain_Automation.simplify_rec @{context} relation_input;
  val _ =
    if relation_result aconv @{term True}
    then () else error "RelsDomain simplifier returned the wrong normal form";
  val relation_pattern = QCP_RelsDomain_Automation.pattern1_inner
    identity_transform @{context} relation_input;
  val _ =
    if relation_pattern aconv @{term True}
    then () else error "RelsDomain pattern transformer returned the wrong term";
  val _ =
    if QCP_RelsDomain_Automation.simplify_rec @{context} @{term True} aconv @{term True}
    then () else error "RelsDomain total simplifier changed an unrelated term";

  val marker_input =
    @{term "MarkerWrapper2 (\<lambda>(a :: int) b c. a + b + c) 1 2 3"};
  val marker_result =
    QCP_RelsDomain_Automation.add_marker_wrapper_rec @{context} marker_input;
  val _ =
    if marker_result aconv @{term "(1 :: int) + 2 + 3"}
    then () else error "RelsDomain marker transformer changed the wrapped term";
  val _ =
    if QCP_RelsDomain_Automation.add_marker_wrapper_rec
        @{context} @{term "5 :: int"} aconv @{term "5 :: int"}
    then () else error "RelsDomain total marker transformer changed an unrelated term";

  val sets_input = @{term "SETS.lift_full True (1 :: int)"};
  val _ =
    if QCP_SetsDomain_Automation.SIMPLIFY_TAC_initial @{context} sets_input
        aconv sets_input
    then () else error "initial SetsDomain SIMPLIFY_TAC was not a no-op";
  val _ =
    if QCP_SetsDomain_Automation.ADD_MARKER_WRAPPER_TAC_initial
        @{context} sets_input aconv sets_input
    then () else error "initial SetsDomain marker hook was not a no-op";
  val _ = expect_term_failure "initial SetsDomain PATTERN1_INNER_TAC"
    (fn () => ignore (QCP_SetsDomain_Automation.PATTERN1_INNER_TAC_initial
      identity_transform @{context} sets_input));
  val sets_result = QCP_SetsDomain_Automation.simplify_rec @{context} sets_input;
  val _ =
    if sets_result aconv @{term True}
    then () else error "SetsDomain simplifier returned the wrong normal form";
  val _ = QCP_SetsDomain_Automation.test_SETS_unit
    @{term "SETS.lift_full True :: int \<Rightarrow> bool"};
  val _ = expect_term_failure "SetsDomain unit recognizer"
    (fn () => QCP_SetsDomain_Automation.test_SETS_unit @{term True});
  val _ =
    if QCP_SetsDomain_Automation.simplify_rec @{context} @{term True} aconv @{term True}
    then () else error "SetsDomain total simplifier changed an unrelated term";

  val element_input =
    @{term "In (Derived_SETS_ELE Prop_PRE_SETS_ELE) (1 :: int)
      (X :: int \<Rightarrow> bool)"};
  val element_result =
    QCP_SetElement_Automation.simplify_rec @{context} element_input;
  val _ =
    if element_result aconv @{term "(X :: int \<Rightarrow> bool) (1 :: int)"}
    then () else error "SetElement simplifier returned the wrong normal form";
  val _ =
    if QCP_SetElement_Automation.simplify_rec @{context} @{term True} aconv @{term True}
    then () else error "SetElement total simplifier changed an unrelated term";

  val setprod_input =
    @{term "SetProd.prod (\<and>) (\<lambda>x :: int. x > 0)
      (\<lambda>y :: int. y < 4) 1 2"};
  val setprod_result = QCP_SetProd_Automation.simplify_rec @{context} setprod_input;
  val _ =
    if setprod_result aconv @{term "(1 :: int) > 0 \<and> (2 :: int) < 4"}
    then () else error "SetProd simplifier returned the wrong normal form";
  val _ =
    if QCP_SetProd_Automation.simplify_rec @{context} @{term True} aconv @{term True}
    then () else error "SetProd total simplifier changed an unrelated term";

  val product = QCP_SetProd_Automation.any_prod @{context}
    @{term "\<lambda>x :: int. x > 0"} @{term "\<lambda>y :: int. y < 4"};
  val expected_product =
    @{term "\<lambda>pair :: int \<times> int. fst pair > 0 \<and> snd pair < 4"};
  val product_text = Syntax.string_of_term @{context} product;
  val expected_product_text = Syntax.string_of_term @{context} expected_product;
  val _ =
    if fastype_of product = fastype_of expected_product andalso
        product_text = expected_product_text
    then () else error "SetProd.any_prod returned the wrong typed normal form";
  val _ = expect_term_failure "SetProd.any_prod"
    (fn () => ignore (QCP_SetProd_Automation.any_prod @{context}
      @{term "1 :: int"} @{term "2 :: int"}));
\<close>

lemma automation_term_transformers_checked: True
  by simp

ML \<open>
structure QCP_SimpleC_Method_Failure_Fixtures =
struct
  fun states ctxt method_source proposition =
    let
      val method_text =
        Method.read_closure_input ctxt (Input.string method_source) |> fst;
      val goal = proposition |> Syntax.read_prop ctxt |> Thm.cterm_of ctxt |> Goal.init;
    in
      Method.evaluate_runtime method_text ctxt [] (ctxt, goal)
      |> Seq.filter_results
      |> Seq.list_of
    end
    handle ERROR _ => [] | THM _ => [] | TYPE _ => [] | TERM _ => [];

  fun assert_not_closed ctxt (stable_key, method_source) =
    let
      val results = states ctxt method_source "False";
      val closed = exists (fn (_, state) => Thm.nprems_of state = 0) results;
    in
      if closed then error (stable_key ^ ": method closed the registered failure vector")
      else ()
    end;
end
\<close>

context CArchSig
begin

ML_val \<open>
  val arch_failure_vectors = [
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::fold_arch#1", "fold_arch"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::solve_arch#1", "solve_arch"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::unfold_arch#1", "unfold_arch")];
  val _ = app (QCP_SimpleC_Method_Failure_Fixtures.assert_not_closed @{context})
    arch_failure_vectors;
\<close>

end


context DerivedPredSig_Internal
begin

ML_val \<open>
  val poly_store_failure_vector =
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::poly_store_unfold#1",
      "poly_store_unfold");
  val _ = QCP_SimpleC_Method_Failure_Fixtures.assert_not_closed @{context}
    poly_store_failure_vector;
\<close>

end

ML_val \<open>
  val failure_vectors = [
    ("SeparationLogic/CNotation.v::CNotationSig_Internal::Ltac::csimpl#1",
      "c_notation_source_contract_Internal.csimpl"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::Goal_apply#1",
      "Goal_apply rule: HOL.refl"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::Intros_R#1", "Intros_R"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::Unfold#1", "Unfold"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::aggressive_pre_process#1",
      "aggressive_pre_process"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::andp_cancel#1", "andp_cancel"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::andp_lift#1",
      "andp_lift ({} :: mem set)"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::apply_sepcon_adjoint#1",
      "apply_sepcon_adjoint"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::asrt_simpl_pure#1",
      "asrt_simpl_pure"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::derivable1_refl_tac#1",
      "derivable1_refl_tac"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::dump_pre_spatial#1",
      "dump_pre_spatial"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::elim_emp#1", "elim_emp"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::entailer_with#1",
      "entailer_with \<open>presburger\<close>"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::pre_process#1", "pre_process"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::pre_process_pure#1",
      "pre_process_pure"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::prop_apply#1",
      "prop_apply rule: LogicTheoremSig.derivable1_refl"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::prop_apply_p#1",
      "prop_apply_p rule: LogicTheoremSig.derivable1_refl"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::sep_apply#1",
      "sep_apply rule: LogicTheoremSig.derivable1_refl"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::sep_apply_left#1",
      "sep_apply_left rule: LogicTheoremSig.derivable1_refl"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::sep_apply_right#1",
      "sep_apply_right rule: LogicTheoremSig.derivable1_refl"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::sep_lift_L#1",
      "sep_lift_L ([{}] :: mem set list)"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::sepcon_assoc_change#1",
      "sepcon_assoc_change"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::simpl_entail#1", "simpl_entail"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::split_pure_and_solve#1",
      "split_pure_and_solve"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::split_pure_spatial#1",
      "split_pure_spatial"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::split_pures#1", "split_pures"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::subst_eqs#1", "subst_eqs"),
    ("SeparationLogic/CommonAssertion.v::DerivedPredSig_Internal::Ltac::wand_elim#1", "wand_elim"),
    ("SeparationLogic/Mem.v::<top>::Ltac::my_destruct#1", "my_destruct H: HOL.refl"),
    ("SeparationLogic/Mem.v::<top>::Ltac::solve_empmem#1", "solve_empmem"),
    ("auxlibs/Idents.v::<top>::Ltac::var_destruct#1", "var_destruct One One"),
    ("auxlibs/VMap.v::VMap::Ltac::inv#1", "VMap.inv H: HOL.refl"),
    ("auxlibs/int_auto.v::<top>::Ltac::int_auto#1", "int_auto"),
    ("auxlibs/int_auto.v::<top>::Ltac::int_auto#2", "int_auto"),
    ("auxlibs/int_auto.v::<top>::Ltac::unsigned_range#1", "unsigned_range"),
    ("compcert_lib/Coqlib.v::<top>::Ltac::decEq#1", "CompCert_Coqlib.decEq"),
    ("compcert_lib/Coqlib.v::<top>::Ltac::exploit#1",
      "CompCert_Coqlib.exploit rule_fact: HOL.refl"),
    ("compcert_lib/Coqlib.v::<top>::Ltac::extlia#1", "CompCert_Coqlib.extlia"),
    ("compcert_lib/Coqlib.v::<top>::Ltac::inv#1", "CompCert_Coqlib.inv H: HOL.refl"),
    ("compcert_lib/Coqlib.v::<top>::Ltac::predSpec#1",
      "CompCert_Coqlib.predSpec (=) (0::int) (0::int) predspec: HOL.refl"),
    ("sets/RelsDomain.v::<top>::Ltac::induction_1n#1",
      "RelsDomain.induction_1n H: HOL.refl"),
    ("sets/RelsDomain.v::<top>::Ltac::induction_n1#1",
      "RelsDomain.induction_n1 H: HOL.refl"),
    ("sets/SetElement.v::<top>::Ltac::unfold_In_in_goal_tac#1",
      "SetElement.unfold_In_in_goal_tac"),
    ("sets/SetElement.v::<top>::Ltac::unfold_In_in_hypo_tac#1",
      "SetElement.unfold_In_in_hypo_tac H: HOL.refl"),
    ("sets/SetsDomain.v::<top>::Ltac::unfold_SETS_in_goal_tac#1",
      "SetsDomain.unfold_SETS_in_goal_tac")];
  val _ = app (QCP_SimpleC_Method_Failure_Fixtures.assert_not_closed @{context})
    failure_vectors;
\<close>

lemma automation_method_failures_checked: True
  by simp

end
