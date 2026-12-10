theory Selected_CommonAssertion_Arity_Test imports "SimpleC_SL.CommonAssertion" begin
ML \<open>
structure Arity_Receipts = struct val rows = Unsynchronized.ref ([]:string list) end;
\<close>
method_setup arity_expected = \<open>Scan.lift Parse.name -- Args.term >> (fn (label,expected) => fn _ =>
  Method.CONTEXT_METHOD (fn _ => Method.RUNTIME (fn state as (ctxt,st) =>
    let val raw=Thm.term_of(Thm.cprem_of st 1)
    in if Thm.nprems_of st=1 andalso
       HOLogic.dest_Trueprop(Logic.strip_assums_concl raw) aconv expected
    then (Arity_Receipts.rows := (label ^ "\t" ^ ML_Syntax.print_string(ML_Syntax.print_term raw)) :: !Arity_Receipts.rows;
      Seq.single(Seq.Result state)) else error("arity residual mismatch: "^label) end)))\<close>
method_setup arity_params = \<open>Scan.repeat(Scan.lift Parse.name) >> (fn expected => fn _ =>
  Method.CONTEXT_METHOD(fn _=>Method.RUNTIME(fn state as (_,st)=>
    if map #1(Logic.strip_params(Thm.term_of(Thm.cprem_of st 1)))=expected
    then Seq.single(Seq.Result state)else error "arity parameter order/name mismatch")))\<close>
method_setup arity_hyp = \<open>Attrib.thm >> (fn expected => fn _ =>
  Method.CONTEXT_METHOD(fn _=>Method.RUNTIME(fn state as (ctxt,st)=>
    if eq_list Term.aconv (Logic.strip_assums_hyp (Thm.term_of (Thm.cprem_of st 1)),
      [Thm.prop_of (Thm.forall_intr_vars expected)])
    then Seq.single(Seq.Result state)else
      (File.write(Path.append(Resources.master_directory(Proof_Context.theory_of ctxt))(Path.basic "ARITY_HYP_DIAGNOSTIC.txt"))
        (ML_Syntax.print_list ML_Syntax.print_term (Logic.strip_assums_hyp(Thm.term_of(Thm.cprem_of st 1)))^
         "\nEXPECTED\n"^ML_Syntax.print_term(Thm.prop_of expected));
       error "arity active premise changed; raw diagnostic exported"))))\<close>
method_setup arity_failure = \<open>Method.text_closure >> (fn cb => fn _ =>
  Method.CONTEXT_METHOD(fn facts=>Method.RUNTIME(fn state as(ctxt,_)=>
    case Seq.pull(Method.evaluate_runtime cb ctxt facts state |> Seq.filter_results)of
      NONE=>Seq.single(Seq.Result state)
    | SOME _=>error "arity failure became success")))\<close>
context DerivedNamesSig
begin
lemma arity_positive_214:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "derivable1 (P []) Q"
  shows "derivable1 (P []) Q"
  apply (insert H)
  apply (Intros)
  apply (arity_expected positive_214 "derivable1 (P []) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_214: True
  apply (Intros)
  apply (arity_expected negative_214 True)
  by (rule TrueI)

lemma arity_positive_215:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0. derivable1 (P [v0]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. P [v0])) Q"
  apply (insert H)
  apply (Intros named0)
  apply (arity_params named0)
  apply (arity_hyp H)
  subgoal for named0
  apply (arity_expected positive_215 "derivable1 (P [named0]) Q")
  by (rule H)
  done

lemma arity_negative_215: True
  apply (arity_failure \<open>Intros named0\<close>)
  apply (arity_expected negative_215 True)
  by (rule TrueI)

lemma arity_positive_216:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1. derivable1 (P [v0,v1]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. P [v0,v1]))) Q"
  apply (insert H)
  apply (Intros named0 named1)
  apply (arity_params named0 named1)
  apply (arity_hyp H)
  subgoal for named0 named1
  apply (arity_expected positive_216 "derivable1 (P [named0,named1]) Q")
  by (rule H)
  done

lemma arity_negative_216: True
  apply (arity_failure \<open>Intros named0 named1\<close>)
  apply (arity_expected negative_216 True)
  by (rule TrueI)

lemma arity_positive_217:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2. derivable1 (P [v0,v1,v2]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. P [v0,v1,v2])))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2)
  apply (arity_params named0 named1 named2)
  apply (arity_hyp H)
  subgoal for named0 named1 named2
  apply (arity_expected positive_217 "derivable1 (P [named0,named1,named2]) Q")
  by (rule H)
  done

lemma arity_negative_217: True
  apply (arity_failure \<open>Intros named0 named1 named2\<close>)
  apply (arity_expected negative_217 True)
  by (rule TrueI)

lemma arity_positive_218:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3. derivable1 (P [v0,v1,v2,v3]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. P [v0,v1,v2,v3]))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3)
  apply (arity_params named0 named1 named2 named3)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3
  apply (arity_expected positive_218 "derivable1 (P [named0,named1,named2,named3]) Q")
  by (rule H)
  done

lemma arity_negative_218: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3\<close>)
  apply (arity_expected negative_218 True)
  by (rule TrueI)

lemma arity_positive_219:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4. derivable1 (P [v0,v1,v2,v3,v4]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. P [v0,v1,v2,v3,v4])))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4)
  apply (arity_params named0 named1 named2 named3 named4)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4
  apply (arity_expected positive_219 "derivable1 (P [named0,named1,named2,named3,named4]) Q")
  by (rule H)
  done

lemma arity_negative_219: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4\<close>)
  apply (arity_expected negative_219 True)
  by (rule TrueI)

lemma arity_positive_220:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5. derivable1 (P [v0,v1,v2,v3,v4,v5]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. P [v0,v1,v2,v3,v4,v5]))))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4 named5)
  apply (arity_params named0 named1 named2 named3 named4 named5)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5
  apply (arity_expected positive_220 "derivable1 (P [named0,named1,named2,named3,named4,named5]) Q")
  by (rule H)
  done

lemma arity_negative_220: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5\<close>)
  apply (arity_expected negative_220 True)
  by (rule TrueI)

lemma arity_positive_221:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6. derivable1 (P [v0,v1,v2,v3,v4,v5,v6]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. P [v0,v1,v2,v3,v4,v5,v6])))))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4 named5 named6)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6
  apply (arity_expected positive_221 "derivable1 (P [named0,named1,named2,named3,named4,named5,named6]) Q")
  by (rule H)
  done

lemma arity_negative_221: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6\<close>)
  apply (arity_expected negative_221 True)
  by (rule TrueI)

lemma arity_positive_222:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7. derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. P [v0,v1,v2,v3,v4,v5,v6,v7]))))))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4 named5 named6 named7)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7
  apply (arity_expected positive_222 "derivable1 (P [named0,named1,named2,named3,named4,named5,named6,named7]) Q")
  by (rule H)
  done

lemma arity_negative_222: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6 named7\<close>)
  apply (arity_expected negative_222 True)
  by (rule TrueI)

lemma arity_positive_223:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8. derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8])))))))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4 named5 named6 named7 named8)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8
  apply (arity_expected positive_223 "derivable1 (P [named0,named1,named2,named3,named4,named5,named6,named7,named8]) Q")
  by (rule H)
  done

lemma arity_negative_223: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6 named7 named8\<close>)
  apply (arity_expected negative_223 True)
  by (rule TrueI)

lemma arity_positive_224:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9. derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]))))))))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9
  apply (arity_expected positive_224 "derivable1 (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9]) Q")
  by (rule H)
  done

lemma arity_negative_224: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9\<close>)
  apply (arity_expected negative_224 True)
  by (rule TrueI)

lemma arity_positive_225:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10. derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10])))))))))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10
  apply (arity_expected positive_225 "derivable1 (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10]) Q")
  by (rule H)
  done

lemma arity_negative_225: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10\<close>)
  apply (arity_expected negative_225 True)
  by (rule TrueI)

lemma arity_positive_226:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11. derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11]))))))))))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11
  apply (arity_expected positive_226 "derivable1 (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11]) Q")
  by (rule H)
  done

lemma arity_negative_226: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11\<close>)
  apply (arity_expected negative_226 True)
  by (rule TrueI)

lemma arity_positive_227:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12. derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12])))))))))))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12
  apply (arity_expected positive_227 "derivable1 (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12]) Q")
  by (rule H)
  done

lemma arity_negative_227: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12\<close>)
  apply (arity_expected negative_227 True)
  by (rule TrueI)

lemma arity_positive_228:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13. derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13]))))))))))))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13
  apply (arity_expected positive_228 "derivable1 (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12,named13]) Q")
  by (rule H)
  done

lemma arity_negative_228: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13\<close>)
  apply (arity_expected negative_228 True)
  by (rule TrueI)

lemma arity_positive_229:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14. derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14])))))))))))))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14
  apply (arity_expected positive_229 "derivable1 (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12,named13,named14]) Q")
  by (rule H)
  done

lemma arity_negative_229: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14\<close>)
  apply (arity_expected negative_229 True)
  by (rule TrueI)

lemma arity_positive_230:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15. derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. exp (\<lambda>v15::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15]))))))))))))))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15
  apply (arity_expected positive_230 "derivable1 (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12,named13,named14,named15]) Q")
  by (rule H)
  done

lemma arity_negative_230: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15\<close>)
  apply (arity_expected negative_230 True)
  by (rule TrueI)

lemma arity_positive_231:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16. derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. exp (\<lambda>v15::nat. exp (\<lambda>v16::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16])))))))))))))))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16
  apply (arity_expected positive_231 "derivable1 (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12,named13,named14,named15,named16]) Q")
  by (rule H)
  done

lemma arity_negative_231: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16\<close>)
  apply (arity_expected negative_231 True)
  by (rule TrueI)

lemma arity_positive_232:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17. derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. exp (\<lambda>v15::nat. exp (\<lambda>v16::nat. exp (\<lambda>v17::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17]))))))))))))))))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17
  apply (arity_expected positive_232 "derivable1 (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12,named13,named14,named15,named16,named17]) Q")
  by (rule H)
  done

lemma arity_negative_232: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17\<close>)
  apply (arity_expected negative_232 True)
  by (rule TrueI)

lemma arity_positive_233:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18. derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. exp (\<lambda>v15::nat. exp (\<lambda>v16::nat. exp (\<lambda>v17::nat. exp (\<lambda>v18::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18])))))))))))))))))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18
  apply (arity_expected positive_233 "derivable1 (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12,named13,named14,named15,named16,named17,named18]) Q")
  by (rule H)
  done

lemma arity_negative_233: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18\<close>)
  apply (arity_expected negative_233 True)
  by (rule TrueI)

lemma arity_positive_234:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19. derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. exp (\<lambda>v15::nat. exp (\<lambda>v16::nat. exp (\<lambda>v17::nat. exp (\<lambda>v18::nat. exp (\<lambda>v19::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19]))))))))))))))))))))) Q"
  apply (insert H)
  apply (Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18 named19)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18 named19)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18 named19
  apply (arity_expected positive_234 "derivable1 (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12,named13,named14,named15,named16,named17,named18,named19]) Q")
  by (rule H)
  done

lemma arity_negative_234: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18 named19\<close>)
  apply (arity_expected negative_234 True)
  by (rule TrueI)

lemma arity_positive_235:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22. derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22]) Q"
  shows "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. exp (\<lambda>v15::nat. exp (\<lambda>v16::nat. exp (\<lambda>v17::nat. exp (\<lambda>v18::nat. exp (\<lambda>v19::nat. exp (\<lambda>v20::nat. exp (\<lambda>v21::nat. exp (\<lambda>v22::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22])))))))))))))))))))))))) Q"
  apply (insert H)
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18 named19 named20 named21 named22\<close>)
  apply (arity_expected positive_235 "derivable1 (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. exp (\<lambda>v15::nat. exp (\<lambda>v16::nat. exp (\<lambda>v17::nat. exp (\<lambda>v18::nat. exp (\<lambda>v19::nat. exp (\<lambda>v20::nat. exp (\<lambda>v21::nat. exp (\<lambda>v22::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22])))))))))))))))))))))))) Q")
  apply (arity_hyp H)
  apply (rule qcp_exists_left)+
  by (rule H)

lemma arity_negative_235: True
  apply (arity_failure \<open>Intros named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18 named19 named20 named21 named22\<close>)
  apply (arity_expected negative_235 True)
  by (rule TrueI)

lemma arity_positive_237:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "derivable1 Q (P [])"
  shows "derivable1 Q (P [])"
  apply (insert H)
  apply (Intros_r)
  apply (arity_expected positive_237 "derivable1 Q (P [])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_237: True
  apply (Intros_r)
  apply (arity_expected negative_237 True)
  by (rule TrueI)

lemma arity_positive_238:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0. derivable1 Q (P [v0])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. P [v0]))"
  apply (insert H)
  apply (Intros_r named0)
  apply (arity_params named0)
  apply (arity_hyp H)
  subgoal for named0
  apply (arity_expected positive_238 "derivable1 Q (P [named0])")
  by (rule H)
  done

lemma arity_negative_238: True
  apply (arity_failure \<open>Intros_r named0\<close>)
  apply (arity_expected negative_238 True)
  by (rule TrueI)

lemma arity_positive_239:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1. derivable1 Q (P [v0,v1])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. P [v0,v1])))"
  apply (insert H)
  apply (Intros_r named0 named1)
  apply (arity_params named0 named1)
  apply (arity_hyp H)
  subgoal for named0 named1
  apply (arity_expected positive_239 "derivable1 Q (P [named0,named1])")
  by (rule H)
  done

lemma arity_negative_239: True
  apply (arity_failure \<open>Intros_r named0 named1\<close>)
  apply (arity_expected negative_239 True)
  by (rule TrueI)

lemma arity_positive_240:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2. derivable1 Q (P [v0,v1,v2])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. P [v0,v1,v2]))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2)
  apply (arity_params named0 named1 named2)
  apply (arity_hyp H)
  subgoal for named0 named1 named2
  apply (arity_expected positive_240 "derivable1 Q (P [named0,named1,named2])")
  by (rule H)
  done

lemma arity_negative_240: True
  apply (arity_failure \<open>Intros_r named0 named1 named2\<close>)
  apply (arity_expected negative_240 True)
  by (rule TrueI)

lemma arity_positive_241:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3. derivable1 Q (P [v0,v1,v2,v3])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. P [v0,v1,v2,v3])))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3)
  apply (arity_params named0 named1 named2 named3)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3
  apply (arity_expected positive_241 "derivable1 Q (P [named0,named1,named2,named3])")
  by (rule H)
  done

lemma arity_negative_241: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3\<close>)
  apply (arity_expected negative_241 True)
  by (rule TrueI)

lemma arity_positive_242:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4. derivable1 Q (P [v0,v1,v2,v3,v4])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. P [v0,v1,v2,v3,v4]))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4)
  apply (arity_params named0 named1 named2 named3 named4)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4
  apply (arity_expected positive_242 "derivable1 Q (P [named0,named1,named2,named3,named4])")
  by (rule H)
  done

lemma arity_negative_242: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4\<close>)
  apply (arity_expected negative_242 True)
  by (rule TrueI)

lemma arity_positive_243:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5. derivable1 Q (P [v0,v1,v2,v3,v4,v5])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. P [v0,v1,v2,v3,v4,v5])))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4 named5)
  apply (arity_params named0 named1 named2 named3 named4 named5)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5
  apply (arity_expected positive_243 "derivable1 Q (P [named0,named1,named2,named3,named4,named5])")
  by (rule H)
  done

lemma arity_negative_243: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5\<close>)
  apply (arity_expected negative_243 True)
  by (rule TrueI)

lemma arity_positive_244:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6. derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. P [v0,v1,v2,v3,v4,v5,v6]))))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4 named5 named6)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6
  apply (arity_expected positive_244 "derivable1 Q (P [named0,named1,named2,named3,named4,named5,named6])")
  by (rule H)
  done

lemma arity_negative_244: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6\<close>)
  apply (arity_expected negative_244 True)
  by (rule TrueI)

lemma arity_positive_245:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7. derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. P [v0,v1,v2,v3,v4,v5,v6,v7])))))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4 named5 named6 named7)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7
  apply (arity_expected positive_245 "derivable1 Q (P [named0,named1,named2,named3,named4,named5,named6,named7])")
  by (rule H)
  done

lemma arity_negative_245: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6 named7\<close>)
  apply (arity_expected negative_245 True)
  by (rule TrueI)

lemma arity_positive_246:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8. derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8]))))))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8
  apply (arity_expected positive_246 "derivable1 Q (P [named0,named1,named2,named3,named4,named5,named6,named7,named8])")
  by (rule H)
  done

lemma arity_negative_246: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8\<close>)
  apply (arity_expected negative_246 True)
  by (rule TrueI)

lemma arity_positive_247:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9. derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9])))))))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9
  apply (arity_expected positive_247 "derivable1 Q (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9])")
  by (rule H)
  done

lemma arity_negative_247: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9\<close>)
  apply (arity_expected negative_247 True)
  by (rule TrueI)

lemma arity_positive_248:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10. derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10]))))))))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10
  apply (arity_expected positive_248 "derivable1 Q (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10])")
  by (rule H)
  done

lemma arity_negative_248: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10\<close>)
  apply (arity_expected negative_248 True)
  by (rule TrueI)

lemma arity_positive_249:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11. derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11])))))))))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11
  apply (arity_expected positive_249 "derivable1 Q (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11])")
  by (rule H)
  done

lemma arity_negative_249: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11\<close>)
  apply (arity_expected negative_249 True)
  by (rule TrueI)

lemma arity_positive_250:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12. derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12]))))))))))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12
  apply (arity_expected positive_250 "derivable1 Q (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12])")
  by (rule H)
  done

lemma arity_negative_250: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12\<close>)
  apply (arity_expected negative_250 True)
  by (rule TrueI)

lemma arity_positive_251:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13. derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13])))))))))))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13
  apply (arity_expected positive_251 "derivable1 Q (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12,named13])")
  by (rule H)
  done

lemma arity_negative_251: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13\<close>)
  apply (arity_expected negative_251 True)
  by (rule TrueI)

lemma arity_positive_252:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14. derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14]))))))))))))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14
  apply (arity_expected positive_252 "derivable1 Q (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12,named13,named14])")
  by (rule H)
  done

lemma arity_negative_252: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14\<close>)
  apply (arity_expected negative_252 True)
  by (rule TrueI)

lemma arity_positive_253:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15. derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. allp (\<lambda>v15::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15])))))))))))))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15
  apply (arity_expected positive_253 "derivable1 Q (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12,named13,named14,named15])")
  by (rule H)
  done

lemma arity_negative_253: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15\<close>)
  apply (arity_expected negative_253 True)
  by (rule TrueI)

lemma arity_positive_254:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16. derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. allp (\<lambda>v15::nat. allp (\<lambda>v16::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16]))))))))))))))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16
  apply (arity_expected positive_254 "derivable1 Q (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12,named13,named14,named15,named16])")
  by (rule H)
  done

lemma arity_negative_254: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16\<close>)
  apply (arity_expected negative_254 True)
  by (rule TrueI)

lemma arity_positive_255:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17. derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. allp (\<lambda>v15::nat. allp (\<lambda>v16::nat. allp (\<lambda>v17::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17])))))))))))))))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17
  apply (arity_expected positive_255 "derivable1 Q (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12,named13,named14,named15,named16,named17])")
  by (rule H)
  done

lemma arity_negative_255: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17\<close>)
  apply (arity_expected negative_255 True)
  by (rule TrueI)

lemma arity_positive_256:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18. derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. allp (\<lambda>v15::nat. allp (\<lambda>v16::nat. allp (\<lambda>v17::nat. allp (\<lambda>v18::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18]))))))))))))))))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18
  apply (arity_expected positive_256 "derivable1 Q (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12,named13,named14,named15,named16,named17,named18])")
  by (rule H)
  done

lemma arity_negative_256: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18\<close>)
  apply (arity_expected negative_256 True)
  by (rule TrueI)

lemma arity_positive_257:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19. derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. allp (\<lambda>v15::nat. allp (\<lambda>v16::nat. allp (\<lambda>v17::nat. allp (\<lambda>v18::nat. allp (\<lambda>v19::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19])))))))))))))))))))))"
  apply (insert H)
  apply (Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18 named19)
  apply (arity_params named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18 named19)
  apply (arity_hyp H)
  subgoal for named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18 named19
  apply (arity_expected positive_257 "derivable1 Q (P [named0,named1,named2,named3,named4,named5,named6,named7,named8,named9,named10,named11,named12,named13,named14,named15,named16,named17,named18,named19])")
  by (rule H)
  done

lemma arity_negative_257: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18 named19\<close>)
  apply (arity_expected negative_257 True)
  by (rule TrueI)

lemma arity_positive_258:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "\<And>v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22. derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22])"
  shows "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. allp (\<lambda>v15::nat. allp (\<lambda>v16::nat. allp (\<lambda>v17::nat. allp (\<lambda>v18::nat. allp (\<lambda>v19::nat. allp (\<lambda>v20::nat. allp (\<lambda>v21::nat. allp (\<lambda>v22::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22]))))))))))))))))))))))))"
  apply (insert H)
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18 named19 named20 named21 named22\<close>)
  apply (arity_expected positive_258 "derivable1 Q (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. allp (\<lambda>v15::nat. allp (\<lambda>v16::nat. allp (\<lambda>v17::nat. allp (\<lambda>v18::nat. allp (\<lambda>v19::nat. allp (\<lambda>v20::nat. allp (\<lambda>v21::nat. allp (\<lambda>v22::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22]))))))))))))))))))))))))")
  apply (arity_hyp H)
  apply (rule qcp_forall_right)+
  by (rule H)

lemma arity_negative_258: True
  apply (arity_failure \<open>Intros_r named0 named1 named2 named3 named4 named5 named6 named7 named8 named9 named10 named11 named12 named13 named14 named15 named16 named17 named18 named19 named20 named21 named22\<close>)
  apply (arity_expected negative_258 True)
  by (rule TrueI)

lemma arity_positive_261:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "derivable1 Q (P [])"
  shows "derivable1 Q (P [])"
  apply (insert H)
  apply (Exists)
  apply (arity_expected positive_261 "derivable1 Q (P [])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_261: True
  apply (Exists)
  apply (arity_expected negative_261 True)
  by (rule TrueI)

lemma arity_positive_262:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 :: nat
  assumes H: "derivable1 Q (P [v0])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. P [v0]))"
  apply (insert H)
  apply (Exists "v0")
  apply (arity_expected positive_262 "derivable1 Q (P [v0])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_262: True
  apply (arity_failure \<open>Exists "0::nat"\<close>)
  apply (arity_expected negative_262 True)
  by (rule TrueI)

lemma arity_positive_263:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 :: nat
  assumes H: "derivable1 Q (P [v0,v1])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. P [v0,v1])))"
  apply (insert H)
  apply (Exists "v0" "v1")
  apply (arity_expected positive_263 "derivable1 Q (P [v0,v1])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_263: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_263 True)
  by (rule TrueI)

lemma arity_positive_264:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. P [v0,v1,v2]))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2")
  apply (arity_expected positive_264 "derivable1 Q (P [v0,v1,v2])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_264: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_264 True)
  by (rule TrueI)

lemma arity_positive_265:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. P [v0,v1,v2,v3])))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3")
  apply (arity_expected positive_265 "derivable1 Q (P [v0,v1,v2,v3])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_265: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_265 True)
  by (rule TrueI)

lemma arity_positive_266:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. P [v0,v1,v2,v3,v4]))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4")
  apply (arity_expected positive_266 "derivable1 Q (P [v0,v1,v2,v3,v4])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_266: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_266 True)
  by (rule TrueI)

lemma arity_positive_267:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. P [v0,v1,v2,v3,v4,v5])))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4" "v5")
  apply (arity_expected positive_267 "derivable1 Q (P [v0,v1,v2,v3,v4,v5])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_267: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_267 True)
  by (rule TrueI)

lemma arity_positive_268:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. P [v0,v1,v2,v3,v4,v5,v6]))))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4" "v5" "v6")
  apply (arity_expected positive_268 "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_268: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_268 True)
  by (rule TrueI)

lemma arity_positive_269:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. P [v0,v1,v2,v3,v4,v5,v6,v7])))))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7")
  apply (arity_expected positive_269 "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_269: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_269 True)
  by (rule TrueI)

lemma arity_positive_270:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8]))))))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8")
  apply (arity_expected positive_270 "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_270: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_270 True)
  by (rule TrueI)

lemma arity_positive_271:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9])))))))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9")
  apply (arity_expected positive_271 "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_271: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_271 True)
  by (rule TrueI)

lemma arity_positive_272:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10]))))))))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10")
  apply (arity_expected positive_272 "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_272: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_272 True)
  by (rule TrueI)

lemma arity_positive_273:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11])))))))))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11")
  apply (arity_expected positive_273 "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_273: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_273 True)
  by (rule TrueI)

lemma arity_positive_274:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12]))))))))))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12")
  apply (arity_expected positive_274 "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_274: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_274 True)
  by (rule TrueI)

lemma arity_positive_275:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13])))))))))))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13")
  apply (arity_expected positive_275 "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_275: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_275 True)
  by (rule TrueI)

lemma arity_positive_276:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14]))))))))))))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13" "v14")
  apply (arity_expected positive_276 "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_276: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_276 True)
  by (rule TrueI)

lemma arity_positive_277:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. exp (\<lambda>v15::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15])))))))))))))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13" "v14" "v15")
  apply (arity_expected positive_277 "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_277: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_277 True)
  by (rule TrueI)

lemma arity_positive_278:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. exp (\<lambda>v15::nat. exp (\<lambda>v16::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16]))))))))))))))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13" "v14" "v15" "v16")
  apply (arity_expected positive_278 "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_278: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_278 True)
  by (rule TrueI)

lemma arity_positive_279:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. exp (\<lambda>v15::nat. exp (\<lambda>v16::nat. exp (\<lambda>v17::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17])))))))))))))))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13" "v14" "v15" "v16" "v17")
  apply (arity_expected positive_279 "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_279: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_279 True)
  by (rule TrueI)

lemma arity_positive_280:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. exp (\<lambda>v15::nat. exp (\<lambda>v16::nat. exp (\<lambda>v17::nat. exp (\<lambda>v18::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18]))))))))))))))))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13" "v14" "v15" "v16" "v17" "v18")
  apply (arity_expected positive_280 "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_280: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_280 True)
  by (rule TrueI)

lemma arity_positive_281:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. exp (\<lambda>v15::nat. exp (\<lambda>v16::nat. exp (\<lambda>v17::nat. exp (\<lambda>v18::nat. exp (\<lambda>v19::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19])))))))))))))))))))))"
  apply (insert H)
  apply (Exists "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13" "v14" "v15" "v16" "v17" "v18" "v19")
  apply (arity_expected positive_281 "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19])")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_281: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_281 True)
  by (rule TrueI)

lemma arity_positive_282:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 :: nat
  assumes H: "derivable1 Q (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22])"
  shows "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. exp (\<lambda>v15::nat. exp (\<lambda>v16::nat. exp (\<lambda>v17::nat. exp (\<lambda>v18::nat. exp (\<lambda>v19::nat. exp (\<lambda>v20::nat. exp (\<lambda>v21::nat. exp (\<lambda>v22::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22]))))))))))))))))))))))))"
  apply (insert H)
  apply (arity_failure \<open>Exists "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13" "v14" "v15" "v16" "v17" "v18" "v19" "v20" "v21" "v22"\<close>)
  apply (arity_expected positive_282 "derivable1 Q (exp (\<lambda>v0::nat. exp (\<lambda>v1::nat. exp (\<lambda>v2::nat. exp (\<lambda>v3::nat. exp (\<lambda>v4::nat. exp (\<lambda>v5::nat. exp (\<lambda>v6::nat. exp (\<lambda>v7::nat. exp (\<lambda>v8::nat. exp (\<lambda>v9::nat. exp (\<lambda>v10::nat. exp (\<lambda>v11::nat. exp (\<lambda>v12::nat. exp (\<lambda>v13::nat. exp (\<lambda>v14::nat. exp (\<lambda>v15::nat. exp (\<lambda>v16::nat. exp (\<lambda>v17::nat. exp (\<lambda>v18::nat. exp (\<lambda>v19::nat. exp (\<lambda>v20::nat. exp (\<lambda>v21::nat. exp (\<lambda>v22::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22]))))))))))))))))))))))))")
  apply (arity_hyp H)
  apply (rule qcp_exists_right[where witness="v0"])
  apply (rule qcp_exists_right[where witness="v1"])
  apply (rule qcp_exists_right[where witness="v2"])
  apply (rule qcp_exists_right[where witness="v3"])
  apply (rule qcp_exists_right[where witness="v4"])
  apply (rule qcp_exists_right[where witness="v5"])
  apply (rule qcp_exists_right[where witness="v6"])
  apply (rule qcp_exists_right[where witness="v7"])
  apply (rule qcp_exists_right[where witness="v8"])
  apply (rule qcp_exists_right[where witness="v9"])
  apply (rule qcp_exists_right[where witness="v10"])
  apply (rule qcp_exists_right[where witness="v11"])
  apply (rule qcp_exists_right[where witness="v12"])
  apply (rule qcp_exists_right[where witness="v13"])
  apply (rule qcp_exists_right[where witness="v14"])
  apply (rule qcp_exists_right[where witness="v15"])
  apply (rule qcp_exists_right[where witness="v16"])
  apply (rule qcp_exists_right[where witness="v17"])
  apply (rule qcp_exists_right[where witness="v18"])
  apply (rule qcp_exists_right[where witness="v19"])
  apply (rule qcp_exists_right[where witness="v20"])
  apply (rule qcp_exists_right[where witness="v21"])
  apply (rule qcp_exists_right[where witness="v22"])
  by (rule H)

lemma arity_negative_282: True
  apply (arity_failure \<open>Exists "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_282 True)
  by (rule TrueI)

lemma arity_positive_283:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
  assumes H: "derivable1 (P []) Q"
  shows "derivable1 (P []) Q"
  apply (insert H)
  apply (Exists_l)
  apply (arity_expected positive_283 "derivable1 (P []) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_283: True
  apply (Exists_l)
  apply (arity_expected negative_283 True)
  by (rule TrueI)

lemma arity_positive_284:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 :: nat
  assumes H: "derivable1 (P [v0]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. P [v0])) Q"
  apply (insert H)
  apply (Exists_l "v0")
  apply (arity_expected positive_284 "derivable1 (P [v0]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_284: True
  apply (arity_failure \<open>Exists_l "0::nat"\<close>)
  apply (arity_expected negative_284 True)
  by (rule TrueI)

lemma arity_positive_285:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 :: nat
  assumes H: "derivable1 (P [v0,v1]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. P [v0,v1]))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1")
  apply (arity_expected positive_285 "derivable1 (P [v0,v1]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_285: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_285 True)
  by (rule TrueI)

lemma arity_positive_286:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 :: nat
  assumes H: "derivable1 (P [v0,v1,v2]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. P [v0,v1,v2])))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2")
  apply (arity_expected positive_286 "derivable1 (P [v0,v1,v2]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_286: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_286 True)
  by (rule TrueI)

lemma arity_positive_287:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. P [v0,v1,v2,v3]))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3")
  apply (arity_expected positive_287 "derivable1 (P [v0,v1,v2,v3]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_287: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_287 True)
  by (rule TrueI)

lemma arity_positive_288:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. P [v0,v1,v2,v3,v4])))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4")
  apply (arity_expected positive_288 "derivable1 (P [v0,v1,v2,v3,v4]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_288: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_288 True)
  by (rule TrueI)

lemma arity_positive_289:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. P [v0,v1,v2,v3,v4,v5]))))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4" "v5")
  apply (arity_expected positive_289 "derivable1 (P [v0,v1,v2,v3,v4,v5]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_289: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_289 True)
  by (rule TrueI)

lemma arity_positive_290:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5,v6]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. P [v0,v1,v2,v3,v4,v5,v6])))))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4" "v5" "v6")
  apply (arity_expected positive_290 "derivable1 (P [v0,v1,v2,v3,v4,v5,v6]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_290: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_290 True)
  by (rule TrueI)

lemma arity_positive_291:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. P [v0,v1,v2,v3,v4,v5,v6,v7]))))))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7")
  apply (arity_expected positive_291 "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_291: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_291 True)
  by (rule TrueI)

lemma arity_positive_292:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8])))))))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8")
  apply (arity_expected positive_292 "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_292: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_292 True)
  by (rule TrueI)

lemma arity_positive_293:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]))))))))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9")
  apply (arity_expected positive_293 "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_293: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_293 True)
  by (rule TrueI)

lemma arity_positive_294:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10])))))))))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10")
  apply (arity_expected positive_294 "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_294: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_294 True)
  by (rule TrueI)

lemma arity_positive_295:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11]))))))))))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11")
  apply (arity_expected positive_295 "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_295: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_295 True)
  by (rule TrueI)

lemma arity_positive_296:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12])))))))))))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12")
  apply (arity_expected positive_296 "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_296: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_296 True)
  by (rule TrueI)

lemma arity_positive_297:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13]))))))))))))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13")
  apply (arity_expected positive_297 "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_297: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_297 True)
  by (rule TrueI)

lemma arity_positive_298:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14])))))))))))))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13" "v14")
  apply (arity_expected positive_298 "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_298: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_298 True)
  by (rule TrueI)

lemma arity_positive_299:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. allp (\<lambda>v15::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15]))))))))))))))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13" "v14" "v15")
  apply (arity_expected positive_299 "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_299: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_299 True)
  by (rule TrueI)

lemma arity_positive_300:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. allp (\<lambda>v15::nat. allp (\<lambda>v16::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16])))))))))))))))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13" "v14" "v15" "v16")
  apply (arity_expected positive_300 "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_300: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_300 True)
  by (rule TrueI)

lemma arity_positive_301:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. allp (\<lambda>v15::nat. allp (\<lambda>v16::nat. allp (\<lambda>v17::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17]))))))))))))))))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13" "v14" "v15" "v16" "v17")
  apply (arity_expected positive_301 "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_301: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_301 True)
  by (rule TrueI)

lemma arity_positive_302:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. allp (\<lambda>v15::nat. allp (\<lambda>v16::nat. allp (\<lambda>v17::nat. allp (\<lambda>v18::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18])))))))))))))))))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13" "v14" "v15" "v16" "v17" "v18")
  apply (arity_expected positive_302 "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_302: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_302 True)
  by (rule TrueI)

lemma arity_positive_303:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. allp (\<lambda>v15::nat. allp (\<lambda>v16::nat. allp (\<lambda>v17::nat. allp (\<lambda>v18::nat. allp (\<lambda>v19::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19]))))))))))))))))))))) Q"
  apply (insert H)
  apply (Exists_l "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13" "v14" "v15" "v16" "v17" "v18" "v19")
  apply (arity_expected positive_303 "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19]) Q")
  apply (arity_hyp H)
  by (rule H)

lemma arity_negative_303: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_303 True)
  by (rule TrueI)

lemma arity_positive_304:
  fixes P :: "nat list \<Rightarrow> 'm Model_L" and Q :: "'m Model_L"
    and v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 :: nat
  assumes H: "derivable1 (P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22]) Q"
  shows "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. allp (\<lambda>v15::nat. allp (\<lambda>v16::nat. allp (\<lambda>v17::nat. allp (\<lambda>v18::nat. allp (\<lambda>v19::nat. allp (\<lambda>v20::nat. allp (\<lambda>v21::nat. allp (\<lambda>v22::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22])))))))))))))))))))))))) Q"
  apply (insert H)
  apply (arity_failure \<open>Exists_l "v0" "v1" "v2" "v3" "v4" "v5" "v6" "v7" "v8" "v9" "v10" "v11" "v12" "v13" "v14" "v15" "v16" "v17" "v18" "v19" "v20" "v21" "v22"\<close>)
  apply (arity_expected positive_304 "derivable1 (allp (\<lambda>v0::nat. allp (\<lambda>v1::nat. allp (\<lambda>v2::nat. allp (\<lambda>v3::nat. allp (\<lambda>v4::nat. allp (\<lambda>v5::nat. allp (\<lambda>v6::nat. allp (\<lambda>v7::nat. allp (\<lambda>v8::nat. allp (\<lambda>v9::nat. allp (\<lambda>v10::nat. allp (\<lambda>v11::nat. allp (\<lambda>v12::nat. allp (\<lambda>v13::nat. allp (\<lambda>v14::nat. allp (\<lambda>v15::nat. allp (\<lambda>v16::nat. allp (\<lambda>v17::nat. allp (\<lambda>v18::nat. allp (\<lambda>v19::nat. allp (\<lambda>v20::nat. allp (\<lambda>v21::nat. allp (\<lambda>v22::nat. P [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22])))))))))))))))))))))))) Q")
  apply (arity_hyp H)
  apply (rule qcp_forall_left[where witness="v0"])
  apply (rule qcp_forall_left[where witness="v1"])
  apply (rule qcp_forall_left[where witness="v2"])
  apply (rule qcp_forall_left[where witness="v3"])
  apply (rule qcp_forall_left[where witness="v4"])
  apply (rule qcp_forall_left[where witness="v5"])
  apply (rule qcp_forall_left[where witness="v6"])
  apply (rule qcp_forall_left[where witness="v7"])
  apply (rule qcp_forall_left[where witness="v8"])
  apply (rule qcp_forall_left[where witness="v9"])
  apply (rule qcp_forall_left[where witness="v10"])
  apply (rule qcp_forall_left[where witness="v11"])
  apply (rule qcp_forall_left[where witness="v12"])
  apply (rule qcp_forall_left[where witness="v13"])
  apply (rule qcp_forall_left[where witness="v14"])
  apply (rule qcp_forall_left[where witness="v15"])
  apply (rule qcp_forall_left[where witness="v16"])
  apply (rule qcp_forall_left[where witness="v17"])
  apply (rule qcp_forall_left[where witness="v18"])
  apply (rule qcp_forall_left[where witness="v19"])
  apply (rule qcp_forall_left[where witness="v20"])
  apply (rule qcp_forall_left[where witness="v21"])
  apply (rule qcp_forall_left[where witness="v22"])
  by (rule H)

lemma arity_negative_304: True
  apply (arity_failure \<open>Exists_l "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat" "0::nat"\<close>)
  apply (arity_expected negative_304 True)
  by (rule TrueI)

end

end
