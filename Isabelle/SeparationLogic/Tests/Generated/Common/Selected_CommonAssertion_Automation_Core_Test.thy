theory Selected_CommonAssertion_Automation_Core_Test imports "SimpleC_SL.CommonAssertion" begin

method_setup exact_state = \<open>Args.term >> (fn expected => fn _ =>
  Method.CONTEXT_METHOD (fn _ => Method.RUNTIME (fn (ctxt,st) =>
    if Thm.nprems_of st=1 andalso
       HOLogic.dest_Trueprop (Logic.strip_assums_concl (Thm.term_of (Thm.cprem_of st 1))) aconv expected
    then Seq.single (Seq.Result (ctxt,st)) else error "unexpected residual goal")))\<close>

method_setup expect_core_failure = \<open>Method.text_closure >> (fn cb => fn _ =>
  Method.CONTEXT_METHOD (fn facts => Method.RUNTIME (fn (ctxt,st) =>
    case Seq.pull (Method.evaluate_runtime cb ctxt facts (ctxt,st) |> Seq.filter_results) of
      NONE => Seq.single (Seq.Result (ctxt,st))
    | SOME _ => error "expected core method failure became success")))\<close>
method_setup observe_and_rollback = \<open>Method.text_closure -- Args.term >> (fn (cb,expected) => fn ctxt =>
  Method.CONTEXT_METHOD(fn facts=>Method.RUNTIME(fn state=>
    case Seq.pull(Method.evaluate_runtime cb ctxt facts state |> Seq.filter_results) of
      NONE=>error "observation method failed"
    | SOME((_,result),_)=>
        if Thm.nprems_of result<>1 then error "observed wrong preprocessing residual"
        else let val raw = Thm.term_of(Thm.cprem_of result 1);
                 val observed = HOLogic.dest_Trueprop(Logic.strip_assums_concl raw)
             in if Term.aconv(expected,observed) then Seq.single(Seq.Result state)
                else error "observed wrong preprocessing residual" end)))\<close>
method_setup exact_hyp = \<open>Args.term >> (fn expected => fn _ =>
  Method.CONTEXT_METHOD (fn _ => Method.RUNTIME (fn (ctxt,st) =>
    if member (op aconv) (Logic.strip_assums_hyp (Thm.term_of (Thm.cprem_of st 1)))
       (HOLogic.mk_Trueprop expected)
    then Seq.single (Seq.Result (ctxt,st)) else error "ordinary premise changed")))\<close>

method_setup string_worklist = \<open>Args.term >> (fn expected => fn _ =>
  Method.CONTEXT_METHOD (fn _ => Method.RUNTIME (fn (ctxt,st) => if eq_list Term.aconv
    (map #2 (CommonAssertion_Rename.Data.get ctxt), HOLogic.dest_list expected)
    then Seq.single (Seq.Result (ctxt,st)) else error ("unexpected string worklist: " ^
      commas (map (Syntax.string_of_term ctxt o #2) (CommonAssertion_Rename.Data.get ctxt)) ^
      "; expected " ^ Syntax.string_of_term ctxt expected))))\<close>

ML \<open>
  val SOME string_probe = CommonAssertion_Strings.select
    @{prop "FET_alias ''a'' = FET_struct ''b''"};
  val _ = if length string_probe = 2 then () else
    error ("string collector failed: " ^ ML_Syntax.print_term @{term "''a''"});
\<close>

lemma string_scope_order:
  assumes H: "(FET_struct ''b'', FET_alias ''a'', FET_union ''c'') = triple"
  shows "(FET_struct ''b'', FET_alias ''a'', FET_union ''c'') = triple"
  apply (qcp_string_scope \<open>string_worklist "[''a'', ''b'', ''c'']"\<close>)
  apply (exact_state "(FET_struct ''b'', FET_alias ''a'', FET_union ''c'') = triple")
  by (rule H)

method_setup allp_lambda_count = \<open>Scan.lift Parse.nat >> (fn expected => fn _ =>
  Method.CONTEXT_METHOD(fn _=>Method.RUNTIME(fn (ctxt,st)=>
    let
      fun count t = (case strip_comb t of (Const(n,_),args) =>
          if n = @{const_name DerivedNamesSig.allp} andalso not(null args) then
            (case List.last args of Abs(_,_,body)=>1+count body | _=>0) else 0
        | _=>0);
      val goal = HOLogic.dest_Trueprop (Logic.strip_assums_concl (Thm.term_of(Thm.cprem_of st 1)));
      val depth = count (List.last (snd(strip_comb goal)));
    in if depth=expected then Seq.single(Seq.Result(ctxt,st))
       else error("explicit allp lambda count: " ^ string_of_int depth) end)))\<close>
lemma string_scope_shared:
  assumes H: "(FET_alias ''a'', FET_union ''a'') = pair"
  shows "(FET_alias ''a'', FET_union ''a'') = pair"
  apply (qcp_string_scope \<open>string_worklist "[''a'']"\<close>)
  by (rule H)
lemma string_scope_folds_callback_fact:
  assumes H: "FET_alias ''a'' = ty"
  shows "FET_alias ''a'' = ty"
  by (qcp_string_scope \<open>rule H\<close>)
lemma string_scope_empty:
  assumes H: "FET_alias [] = ty"
  shows "FET_alias [] = ty"
  apply (qcp_string_scope \<open>string_worklist "[] :: string list"\<close>)
  by (rule H)

text \<open>This diagnostic step is the source's observed andp exchange, not
  a claim that the complete asrt_complex_simpl algorithm has been ported.\<close>
method_setup cycle_step_fixture = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD
  (fn st =>
    let val steps = Unsynchronized.ref 0;
        fun step state =
          (steps := !steps + 1;
           if !steps > 8 then error "cycle test bound reached"
           else CommonAssertion_Rewrite.once [@{thm qcp_and_comm}] ctxt state);
    in CommonAssertion_Rewrite.guarded_repeat "asrt_complex_simpl" step st end))\<close>
method_setup cycle_noop_fixture = \<open>Scan.succeed (fn _ => SIMPLE_METHOD
  (CommonAssertion_Rewrite.guarded_repeat "no-op-fixture" all_tac))\<close>
method_setup expect_cycle_rollback = \<open>Method.text_closure >> (fn cb => fn _ =>
  Method.CONTEXT_METHOD (fn facts => Method.RUNTIME (fn (ctxt,st) =>
    let
      val fixes = Variable.dest_fixes ctxt;
      val definitions = map (fn (lhs,rhs,_) => (lhs,rhs)) (CommonAssertion_Rename.Data.get ctxt);
      val result = Exn.capture (fn () => Seq.pull
        (Method.evaluate_runtime cb ctxt facts (ctxt,st) |> Seq.filter_results)) ();
      val _ = (case result of
          Exn.Exn (ERROR msg) =>
            if String.isPrefix "source-tactic-cycle [asrt_complex_simpl] period=2:" msg then ()
            else error ("unexpected cycle diagnostic: " ^ msg)
        | Exn.Exn exn => Exn.reraise exn
        | _ => error "cycle became success or soft failure");
      val _ = if Variable.dest_fixes ctxt = fixes andalso
        eq_list (fn ((a,b),(c,d)) => Term.aconv (a,c) andalso Term.aconv (b,d))
          (definitions, map (fn (lhs,rhs,_) => (lhs,rhs)) (CommonAssertion_Rename.Data.get ctxt))
        then () else error "cycle leaked a local definition";
    in Seq.single (Seq.Result (ctxt,st)) end)))\<close>

lemma wrong_goal_fails: True
  apply (expect_core_failure \<open>Exists 0\<close>)
  apply (expect_core_failure \<open>Exists_l 0\<close>)
  apply (expect_core_failure \<open>Split\<close>)
  by (rule TrueI)

definition closed_unfold_goal :: bool where "closed_unfold_goal = True"
definition applied_unfold_goal :: "nat \<Rightarrow> bool" where "applied_unfold_goal n = (n=n)"
lemma unfold_closed_definition: closed_unfold_goal
  apply Unfold
  apply (exact_state True)
  by (rule TrueI)
lemma unfold_application_noop: "applied_unfold_goal n"
  apply Unfold
  apply (exact_state "applied_unfold_goal n")
  by (simp only: applied_unfold_goal_def)
lemma eexists_rejects_ordinary_existential: "\<exists>n::nat. n=n"
  apply (expect_core_failure \<open>eExists\<close>)
  by blast
lemma preprocess_left_branch: "False \<or> True"
  apply (observe_and_rollback \<open>LLM_pre_process \<open>fail\<close>\<close> False)
  by simp
lemma aggressive_right_branch: "False \<or> True"
  apply aggressive_pre_process
  apply (exact_state True)
  by (rule TrueI)
lemma preprocess_true: True
  by pre_process

lemma solver_assumption: "P \<Longrightarrow> P"
  by (simpl_auto_with \<open>fail\<close>)
lemma solver_not_classical: "P \<or> \<not>P"
  apply (expect_core_failure \<open>simpl_auto_with \<open>fail\<close>\<close>)
  by blast
lemma solver_callback_must_close:
  "(P \<or> \<not>P) \<and> (Q \<or> \<not>Q)"
  apply (expect_core_failure \<open>simpl_auto_with \<open>rule conjI\<close>\<close>)
  by blast
lemma solver_branch_order:
  "(P \<or> \<not>P) \<and> ((Q \<or> \<not>Q) \<and> (R \<or> \<not>R))"
  apply (simpl_entail_with \<open>fail\<close>)
  apply blast
  apply blast
  by blast
lemma solver_context_assumption:
  assumes H: P
  shows P
  by (simpl_auto_with \<open>fail\<close>)
lemma solver_context_false:
  assumes H: False
  shows P
  by (simpl_auto_with \<open>fail\<close>)

context DerivedNamesSig
begin
schematic_goal cancellation_does_not_invent_false: "?A |-- B"
  by andp_cancel
ML \<open>
  val (_,args) = strip_comb (HOLogic.dest_Trueprop
    (Logic.strip_assums_concl (Thm.prop_of @{thm cancellation_does_not_invent_false})));
  val _ = if Term.aconv(nth args (length args-2),List.last args) then ()
    else error "cancellation invented a different antecedent";
\<close>
schematic_goal pure_intro_does_not_invent_prefix: "?A |-- B"
  apply pureIntros_without_rename
  by (rule qcp_automation_derivable1_refl)
lemma shared_allp_lambda_syntax:
  fixes P :: "nat \<Rightarrow> 'm Model_L"
  assumes H: "exp P |-- allp (\<lambda>x. P x)"
  shows "exp P |-- allp (\<lambda>x. P x)"
  apply (Rename \<open>allp_lambda_count 1\<close>)
  apply (allp_lambda_count 1)
  by (rule H)
lemma intros_R_explicit_chain:
  fixes P :: "nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> 'm Model_L"
  assumes H: "\<And>x y z. A |-- P x y z"
  shows "A |-- allp (\<lambda>x. allp (\<lambda>y. allp (\<lambda>z. P x y z)))"
  apply Intros_R
  subgoal for x y z by (rule H)
  done
lemma intros_R_partial_function:
  fixes P :: "nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> 'm Model_L"
  assumes H: "\<And>x y. A |-- allp (P x y)"
  shows "A |-- allp (\<lambda>x. allp (\<lambda>y. allp (P x y)))"
  apply Intros_R
  subgoal for x y
    apply (exact_state "A |-- allp (P x y)")
    by (rule H)
  done
lemma intros_R_collision_noop:
  fixes x :: nat and P :: "nat \<Rightarrow> 'm Model_L"
  assumes H: "A |-- allp (\<lambda>x. P x)"
  shows "A |-- allp (\<lambda>x. P x)"
  apply Intros_R
  apply (exact_state "A |-- allp (\<lambda>x. P x)")
  by (rule H)
lemma allp_lambda_syntax:
  fixes P :: "nat \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> 'm Model_L"
  assumes H: "\<And>x y z. A |-- P x y z"
  shows "A |-- allp (\<lambda>x. allp (\<lambda>y. allp (\<lambda>z. P x y z)))"
  apply (allp_lambda_count 3)
  apply (Rename \<open>allp_lambda_count 3\<close>)
  apply asrt_simpl
  apply (allp_lambda_count 3)
  using H by (auto simp: derivable1_def allp_def)
lemma intros_then_exists_bound_name:
  fixes P :: "nat \<Rightarrow> 'm Model_L"
  shows "exp P |-- exp P"
  apply (Intros witness)
  apply (Exists witness)
  by (rule qcp_automation_derivable1_refl)
lemma intros_two_bound_types:
  fixes P :: "nat \<Rightarrow> bool \<Rightarrow> 'm Model_L"
  shows "exp (\<lambda>n. exp (P n)) |-- exp (\<lambda>n. exp (P n))"
  apply (Intros first second)
  apply (Exists first second)
  by (rule qcp_automation_derivable1_refl)
lemma intros_bound_expression:
  fixes P :: "nat \<Rightarrow> 'm Model_L"
  assumes H: "\<And>n. P n |-- P (n+1)"
  shows "exp P |-- exp P"
  apply (Intros witness)
  apply (Exists "witness+1")
  subgoal for witness by (rule H)
  done
lemma intros_right_named:
  fixes P :: "nat \<Rightarrow> 'm Model_L"
  assumes H: "\<And>n. A |-- P n"
  shows "A |-- allp P"
  apply (Intros_r witness)
  subgoal for witness by (rule H)
  done
lemma intro_name_collision:
  fixes used :: nat and P :: "nat \<Rightarrow> 'm Model_L"
  assumes H: "exp P |-- Q"
  shows "exp P |-- Q"
  apply (expect_core_failure \<open>left_intro used\<close>)
  by (rule H)
lemma intros_overflow_rejected: True
  apply (expect_core_failure \<open>Intros x x x x x x x x x x x x x x x x x x x x x\<close>)
  by (rule TrueI)
lemma intro_unused_anonymous_rejected:
  assumes H: "A |-- B"
  shows "exp (\<lambda>_::nat. A) |-- B"
  apply (expect_core_failure \<open>Intros _\<close>)
  by (rule qcp_exists_left; rule H)
lemma intro_used_anonymous_rejected:
  fixes P :: "nat \<Rightarrow> 'm Model_L"
  assumes H: "exp P |-- Q"
  shows "exp P |-- Q"
  apply (expect_core_failure \<open>Intros _\<close>)
  by (rule H)
lemma intro_nonidentifier_patterns_rejected:
  fixes P :: "(nat \<times> nat) \<Rightarrow> 'm Model_L"
  assumes H: "exp P |-- Q"
  shows "exp P |-- Q"
  apply (expect_core_failure \<open>Intros "?fresh"\<close>)
  apply (expect_core_failure \<open>Intros "[first second]"\<close>)
  by (rule H)
lemma exists_two_types:
  fixes P :: "nat \<Rightarrow> bool \<Rightarrow> 'm Model_L"
  assumes H: "A |-- P n b"
  shows "A |-- exp (\<lambda>x. exp (P x))"
  apply (Exists n b)
  apply (exact_state "A |-- P n b")
  by (rule H)
lemma rename_keeps_witness_schematic:
  fixes P :: "nat \<Rightarrow> 'm Model_L"
  assumes H: "A |-- P n"
  shows "A |-- exp P"
  apply eExists
  by (Rename \<open>rule H\<close>)
lemma rename_two_schematic_types:
  fixes P :: "nat \<Rightarrow> bool \<Rightarrow> 'm Model_L"
  assumes H: "A |-- P n b"
  shows "A |-- exp (\<lambda>x. exp (P x))"
  apply eExists
  apply eExists
  by (Rename \<open>rule H\<close>)
lemma rename_schematic_expression:
  fixes P :: "nat \<Rightarrow> 'm Model_L"
  assumes H: "A |-- P (n+1)"
  shows "A |-- exp (\<lambda>x. P (x+1))"
  apply eExists
  by (Rename \<open>rule H\<close>)
lemma rename_schematic_overlap:
  fixes P :: "nat \<Rightarrow> 'm Model_L"
  shows "P n |-- exp P"
  apply eExists
  apply (Rename \<open>rule qcp_automation_derivable1_refl\<close>)
  by (rule qcp_automation_derivable1_refl)
lemma exists_zero_normalizes:
  assumes H: "A |-- B"
  shows "andp truep A |-- B"
  apply Exists
  apply (exact_state "A |-- B")
  by (rule H)
lemma exists_twenty:
  assumes H: "A |-- P [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]"
  shows "A |-- exp (\<lambda>w0::nat. exp (\<lambda>w1::nat. exp (\<lambda>w2::nat. exp (\<lambda>w3::nat. exp (\<lambda>w4::nat. exp (\<lambda>w5::nat. exp (\<lambda>w6::nat. exp (\<lambda>w7::nat. exp (\<lambda>w8::nat. exp (\<lambda>w9::nat. exp (\<lambda>w10::nat. exp (\<lambda>w11::nat. exp (\<lambda>w12::nat. exp (\<lambda>w13::nat. exp (\<lambda>w14::nat. exp (\<lambda>w15::nat. exp (\<lambda>w16::nat. exp (\<lambda>w17::nat. exp (\<lambda>w18::nat. exp (\<lambda>w19::nat. P [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,w18,w19]))))))))))))))))))))"
  apply (Exists 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19)
  apply (exact_state "A |-- P [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]")
  by (rule H)
lemma exists_overflow_rejected: True
  apply (expect_core_failure \<open>Exists 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0\<close>)
  by (rule TrueI)
method exists_forward for n :: nat = (Exists n)
lemma exists_eisbach_parameter:
  fixes P :: "nat \<Rightarrow> 'm Model_L"
  assumes H: "A |-- P n"
  shows "A |-- exp P"
  apply (exists_forward n)
  apply (exact_state "A |-- P n")
  by (rule H)
lemma and_cancel_common_prefix:
  assumes H: "B |-- C"
  shows "andp A B |-- andp A C"
  apply andp_cancel
  apply (exact_state "B |-- C")
  by (rule H)
lemma and_cancel_extract_pure:
  assumes H: "b \<Longrightarrow> A |-- B"
  shows "andp (coq_prop b) A |-- B"
  apply andp_cancel
  apply (exact_hyp b)
  apply (exact_state "A |-- B")
  by (rule H; assumption)
lemma and_cancel_or_noop:
  assumes H: "orp A B |-- C"
  shows "orp A B |-- C"
  apply andp_cancel
  apply (exact_state "orp A B |-- C")
  by (rule H)
lemma and_cancel_pure_goal:
  "A |-- coq_prop (b \<or> \<not>b)"
  apply andp_cancel
  apply (exact_state "b \<or> \<not>b")
  by blast
lemma rename_solver_context_assumption:
  assumes H: "A |-- B"
  shows "A |-- B"
  by (Rename \<open>simpl_auto_with \<open>fail\<close>\<close>)
lemma rename_pure_computation:
  "A |-- coq_prop ((n::nat)=n)"
  by (Rename \<open>andp_cancel\<close>)
lemma direct_cycle_rollback:
  assumes H: "andp (sepcon A B) (sepcon C D) |-- R"
  shows "andp (sepcon A B) (sepcon C D) |-- R"
  apply (expect_cycle_rollback \<open>cycle_step_fixture\<close>)
  apply (exact_state "andp (sepcon A B) (sepcon C D) |-- R")
  by (rule H)
lemma rename_cannot_swallow_cycle:
  assumes H: "andp (sepcon A B) (sepcon C D) |-- R"
  shows "andp (sepcon A B) (sepcon C D) |-- R"
  apply (expect_cycle_rollback \<open>Rename \<open>cycle_step_fixture\<close>\<close>)
  apply (exact_state "andp (sepcon A B) (sepcon C D) |-- R")
  by (rule H)
lemma actual_complex_cycle:
  assumes H: "andp (sepcon A B) (sepcon C D) |-- R"
  shows "andp (sepcon A B) (sepcon C D) |-- R"
  apply (expect_cycle_rollback \<open>asrt_complex_simpl\<close>)
  apply (expect_cycle_rollback \<open>Rename \<open>asrt_simpl_pure\<close>\<close>)
  by (rule H)
lemma global_lift:
  assumes H: "andp C (sepcon A B) |-- andp C (andp D E)"
  shows "andp (sepcon A B) C |-- andp D (andp C E)"
  apply asrt_complex_simpl
  apply (exact_state "andp C (sepcon A B) |-- andp C (andp D E)")
  by (rule H)
lemma missing_lift:
  fixes C :: "'m set"
  assumes H: "A |-- B"
  shows "A |-- B"
  apply (sepcon_lift C)
  apply (exact_state "A |-- B")
  apply (expect_core_failure \<open>andp_lift C\<close>)
  by (rule H)
lemma bound_body_not_rewritten:
  fixes P Q :: "nat \<Rightarrow> 'm set"
  assumes H: "allp (\<lambda>n. andp (sepcon (P n) A) (Q n)) |-- R"
  shows "allp (\<lambda>n. andp (sepcon (P n) A) (Q n)) |-- R"
  apply asrt_complex_simpl
  apply (exact_state "allp (\<lambda>n. andp (sepcon (P n) A) (Q n)) |-- R")
  by (rule H)
lemma bound_tt_not_rewritten:
  fixes P :: "nat \<Rightarrow> 'm set"
  assumes H: "allp (\<lambda>n. andp TT (P n)) |-- R"
  shows "allp (\<lambda>n. andp TT (P n)) |-- R"
  apply TT_simpl
  apply (exact_state "allp (\<lambda>n. andp TT (P n)) |-- R")
  by (rule H)
lemma positive_distribution_unchanged:
  assumes H: "R |-- sepcon (orp P Q) S"
  shows "R |-- sepcon (orp P Q) S"
  apply asrt_complex_simpl
  apply (exact_state "R |-- sepcon (orp P Q) S")
  by (rule H)
lemma negative_distribution:
  assumes H: "orp (sepcon P S) (sepcon Q S) |-- R"
  shows "sepcon (orp P Q) S |-- R"
  apply asrt_complex_simpl
  apply (exact_state "orp (sepcon P S) (sepcon Q S) |-- R")
  by (rule H)
lemma pure_prefix_intro:
  assumes H: "b \<Longrightarrow> P |-- Q"
  shows "andp (coq_prop b) P |-- Q"
  apply pureIntros_without_rename
  apply (exact_hyp b)
  apply (exact_state "P |-- Q")
  by (rule H, assumption)
lemma mixed_pure_sep:
  assumes H: "andp (coq_prop b) (sepcon P Q) |-- R"
  shows "sepcon (andp P (coq_prop b)) Q |-- R"
  apply asrt_simpl_pure
  apply (exact_state "andp (coq_prop b) (sepcon P Q) |-- R")
  by (rule H)
lemma existential_and:
  fixes P :: "nat \<Rightarrow> 'm set"
  assumes H: "exp (\<lambda>x. andp (P x) Q) |-- R"
  shows "andp (exp P) Q |-- R"
  apply asrt_complex_simpl
  apply (exact_state "exp (\<lambda>x. andp (P x) Q) |-- R")
  by (rule H)
lemma legitimate_noop_is_not_a_cycle: "P |-- P"
  apply cycle_noop_fixture
  apply cycle_noop_fixture
  apply (exact_state "P |-- P")
  by (simp add: derivable1_def)
lemma tt_exact:
  assumes H: "P |-- Q"
  shows "(TT && (P && TT)) |-- Q"
  apply TT_simpl
  apply (exact_state "P |-- Q")
  by (rule H)
lemma assoc_exact:
  assumes H: "(P && (Q && R)) |-- S"
  shows "((P && Q) && R) |-- S"
  apply andp_assoc_change
  apply (exact_state "(P && (Q && R)) |-- S")
  by (rule H)
lemma tt_noop: "P |-- P"
  apply TT_simpl
  apply (exact_state "P |-- P")
  by (simp add: derivable1_def)
lemma untouched_premise:
  assumes H: "Q |-- S"
  shows "(P && TT) |-- R \<Longrightarrow> (TT && Q) |-- S"
  apply TT_simpl
  apply (exact_hyp "(P && TT) |-- R")
  apply (exact_state "Q |-- S")
  by (rule H)
lemma witness_right:
  assumes H: "P |-- Q (n::nat)"
  shows "P |-- exp Q"
  apply (Exists n)
  apply (exact_state "P |-- Q n")
  by (rule H)
lemma witness_left:
  assumes H: "P (n::nat) |-- Q"
  shows "allp P |-- Q"
  apply (Exists_l n)
  apply (exact_state "P n |-- Q")
  by (rule H)
lemma distributed_split:
  assumes L: "sepcon P R |-- S" and R: "sepcon Q R |-- S"
  shows "sepcon (orp P Q) R |-- S"
  apply Split
  apply (rule L)
  by (rule R)
end

context LogicTheoremSig
begin
lemma wand_adjoint_residual:
  assumes H: "sepcon P Q |-- R"
  shows "P |-- wand Q R"
  apply wand_elim
  apply (exact_state "sepcon P Q |-- R")
  by (rule H)
lemma wand_unit_residual:
  assumes H: "P |-- emp"
  shows "P |-- wand emp emp"
  apply wand_elim
  apply (exact_state "P |-- emp")
  by (rule H)
lemma split_mixed_order:
  assumes HS: "A |-- S" and HP: "A |-- coq_prop p"
  shows "A |-- andp (coq_prop p) S"
  apply split_pure_spatial
  apply (rule HS)
  apply (exact_state "A |-- coq_prop p")
  by (rule HP)
lemma split_all_pures_order:
  assumes HP: "A |-- coq_prop p" and HQ: "A |-- coq_prop q" and HR: "A |-- coq_prop r"
  shows "A |-- andp (coq_prop p) (andp (coq_prop q) (coq_prop r))"
  apply split_pures
  apply (rule HP)
  apply (rule HQ)
  by (rule HR)
lemma split_mixed_rejects_spatial_pair:
  assumes H: "A |-- andp B C"
  shows "A |-- andp B C"
  apply (expect_core_failure \<open>split_pure_spatial\<close>)
  by (rule H)
lemma split_pures_mixed_noop:
  assumes H: "A |-- andp (coq_prop p) S"
  shows "A |-- andp (coq_prop p) S"
  apply split_pures
  apply (exact_state "A |-- andp (coq_prop p) S")
  by (rule H)
lemma cancel_with_string_scope:
  fixes P :: "lvalue_expr \<Rightarrow> 'm Model_L"
  assumes H: "B |-- C"
  shows "sepcon (P (LE_var ''x'')) B |-- sepcon (P (LE_var ''x'')) C"
  apply cancel
  apply (exact_state "B |-- C")
  by (rule H)
lemma entailer_callback:
  "A |-- coq_prop ((n::nat) \<le> n+1)"
  by (entailer_with \<open>presburger\<close>)
lemma cancel_common_prefix:
  assumes H: "B |-- C"
  shows "sepcon A B |-- sepcon A C"
  apply sepcon_cancel
  apply (exact_state "B |-- C")
  by (rule H)
lemma cancel_reordered_prefix:
  assumes H: "C |-- D"
  shows "sepcon A (sepcon B C) |-- sepcon B (sepcon A D)"
  apply sepcon_cancel
  apply (exact_state "C |-- D")
  by (rule H)
lemma cancel_residual_emp:
  assumes H: "emp |-- B"
  shows "A |-- sepcon A B"
  apply sepcon_cancel
  apply (exact_state "emp |-- B")
  by (rule H)
lemma cancel_unknown_noop:
  assumes H: "A |-- B"
  shows "A |-- B"
  apply sepcon_cancel
  apply (exact_state "A |-- B")
  by (rule H)
lemma cancel_exists_noop:
  assumes H: "A |-- exp P"
  shows "A |-- exp P"
  apply sepcon_cancel
  apply (exact_state "A |-- exp P")
  by (rule H)
lemma emp_normalizes:
  assumes H: "P |-- Q"
  shows "sepcon emp P |-- sepcon Q emp"
  apply asrt_complex_simpl
  apply (exact_state "P |-- Q")
  by (rule H)
lemma sep_assoc_exact:
  assumes H: "sepcon P (sepcon Q R) |-- S"
  shows "sepcon (sepcon P Q) R |-- S"
  apply sepcon_assoc_change
  apply (exact_state "sepcon P (sepcon Q R) |-- S")
  by (rule H)
end

context DerivedPredSig
begin
lemma poly_partial_application:
  assumes H: "K store_bool"
  shows "K (poly_store FET_bool)"
  apply poly_store_unfold
  apply (exact_state "K store_bool")
  by (rule H)
lemma macro_dispatch_prefix:
  assumes H: "store_int x z |-- Q"
  shows "poly_store FET_int x z |-- Q"
  apply asrt_simpl
  apply (exact_state "store_int x z |-- Q")
  by (rule H)
lemma poly_type_priority:
  assumes H: "andp (store_bool x z) (typed_poly_store FET_int x (FETV_Z z)) |-- Q"
  shows "andp (typed_poly_store FET_bool x (FETV_Z z))
    (typed_poly_store FET_int x (FETV_Z z)) |-- Q"
  apply poly_store_unfold
  apply (exact_state "andp (store_bool x z) (typed_poly_store FET_int x (FETV_Z z)) |-- Q")
  by (rule H)
lemma poly_head_priority:
  assumes H: "andp (store_int x z) (poly_store FET_bool x z) |-- Q"
  shows "andp (typed_poly_store FET_int x (FETV_Z z)) (poly_store FET_bool x z) |-- Q"
  apply poly_store_unfold
  apply (exact_state "andp (store_int x z) (poly_store FET_bool x z) |-- Q")
  by (rule H)
lemma poly_all_selected:
  assumes H: "andp (store_bool x z) (store_bool y z) |-- Q"
  shows "andp (typed_poly_store FET_bool x (FETV_Z z))
    (typed_poly_store FET_bool y (FETV_Z z)) |-- Q"
  apply poly_store_unfold
  apply (exact_state "andp (store_bool x z) (store_bool y z) |-- Q")
  by (rule H)
lemma poly_preserves_premise:
  "poly_store FET_int x z = P \<Longrightarrow> poly_store FET_int x z = P"
  apply poly_store_unfold
  apply (exact_hyp "poly_store FET_int x z = P")
  apply (exact_state "store_int x z = P")
  by (simp only: poly_store_def front_end_type.simps)
lemma poly_unknown_type_noop:
  assumes H: "poly_store ty x z |-- Q"
  shows "poly_store ty x z |-- Q"
  apply poly_store_unfold
  apply (exact_state "poly_store ty x z |-- Q")
  by (rule H)
end

end
