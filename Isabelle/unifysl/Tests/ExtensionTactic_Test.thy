theory ExtensionTactic_Test
  imports Unifysl.Classical
begin

text \<open>Registry methods add proved facts and do not solve the target.
  The Isar command exposes a persistent source-named fact.\<close>

lemma test_named_cpSC:
  assumes PD: "ProvableFromDerivable provable derivable"
    and B: "BasicSequentCalculus derivable"
    and M: "MinimumSequentCalculus impp derivable"
    and AX: "MinimumAxiomatization impp provable"
    and N: "IntuitionisticNegAxiomatization impp negp provable"
    and C: "ClassicalAxiomatization impp provable"
  shows "ClassicalSequentCalculus negp derivable"
proof -
  pose_registered P2D_reg_token 10
  pose_registered P2D_reg_token 10
  have "ClassicalSequentCalculus negp derivable" by (rule cpSC1)
  show ?thesis by (rule cpSC)
qed

lemma test_AddSC:
  assumes AX: "MinimumAxiomatization impp provable"
  shows "BasicSequentCalculus (MinimumProvable_Operations.Provable2Derivable impp provable)"
  using AX
  apply AddSequentCalculus
  by assumption

lemma test_AddAXSC_GammaDP:
  assumes B: "BasicSequentCalculus derivable"
    and M: "MinimumSequentCalculus impp derivable"
    and FW: "FiniteWitnessedSequentCalculus derivable"
  shows "DerivableFromProvable impp (Derivable.Derivable2Provable derivable) derivable"
  using B M FW
  apply AddAxiomatizationFromSequentCalculus
  by assumption

lemma test_AddAXSC_minAX:
  assumes B: "BasicSequentCalculus derivable"
    and M: "MinimumSequentCalculus impp derivable"
  shows "MinimumAxiomatization impp (Derivable.Derivable2Provable derivable)"
  using B M
  apply AddAxiomatizationFromSequentCalculus
  by assumption

lemma test_AddAXD:
  "ProvableFromDerivable1 impp (MinimumDerivable1_Operations.Derivable12Provable impp derivable1) derivable1"
  apply (AddAxiomatizationFromDeduction impp derivable1)
  by assumption

lemma test_AddAxiomatization_sequent:
  assumes B: "BasicSequentCalculus derivable"
    and M: "MinimumSequentCalculus impp derivable"
  shows "MinimumAxiomatization impp (Derivable.Derivable2Provable derivable)"
  using B M
  apply AddAxiomatization
  by assumption

lemma test_AddAxiomatization_deduction:
  "ProvableFromDerivable1 impp (MinimumDerivable1_Operations.Derivable12Provable impp derivable1) derivable1"
  apply (AddAxiomatization impp derivable1)
  by assumption

lemma test_AddDeduction:
  assumes AX: "MinimumAxiomatization impp provable"
  shows "BasicDeduction (MinimumProvable_Operations.Provable2Derivable1 impp provable)"
  using AX apply AddDeduction by assumption

lemma test_AddEquiv:
  assumes AX: "MinimumAxiomatization impp provable"
  shows "BasicLogicEquiv (MinimumProvable_Operations.Provable2Equiv impp provable)"
  using AX apply AddEquiv by assumption

lemma test_missing_registration_fallback: True
  apply (pose_proof_P2D_instance 99 | succeed)
  by (rule TrueI)

ML \<open>
val ctxt = @{context};
val entry = the (Unifysl_Proof_Registry.lookup ctxt @{term P2D_reg_token} 10);
val _ = if #local_name entry = "cpSC" andalso
  Thm.eq_thm_prop (#rule entry, @{thm Axiomatization2SequentCalculus_cpSC}) then ()
  else error "Index 10 does not select the actual classical conversion";
val _ = if is_none (Unifysl_Proof_Registry.lookup ctxt @{term P2D_reg_token} 99) then ()
  else error "Missing index was treated as an offset";
val _ = if is_none (Unifysl_Proof_Registry.pose ctxt [] @{term P2D_reg_token} 10) then ()
  else error "Unproved prerequisites became a fact";
val _ = if can (Unifysl_Proof_Registry.pose ctxt [] @{term P2D_reg_token}) 99 then
  error "Absent registration must fail" else ();
val _ = if null (Unifysl_Proof_Registry.collect ctxt [] @{term P2D_reg_token} 99) then ()
  else error "Iteration did not stop at the gap";

(* Actual registered method execution, including goal preservation and no-op. *)
fun execute ctxt text facts st =
  let val (method,_) = Method.read_closure_input ctxt (Input.string text)
  in #2 (Seq.the_result "Method failed" (Method.evaluate method ctxt facts (ctxt,st))) end;
val original=Goal.init @{cprop True};
val no_op=execute ctxt "pose_proof_P2D_instance 10" [] original;
val _=if Thm.eq_thm_prop (original,no_op) then () else error "Missing prerequisites changed goal";
val _=if can (fn () => execute ctxt "pose_proof_P2D_instance 99" [] original) ()
  then error "Unregistered method entry succeeded" else ();

fun put kind index name rule = Context.proof_map
  (Unifysl_Proof_Registry.Data.map (Symtab.update
    (Unifysl_Proof_Registry.key kind index,
     {kind=kind,index=index,local_name=name,rule=rule})));
val isolated=ctxt
  |> put @{term P2D_reg_token} 42 "inserted" @{thm TrueI};
fun check_insert context =
  let val result=execute context "pose_proof_P2D_instance 42" [] original;
      val goal=hd (Thm.prems_of result)
  in if Thm.nprems_of result=1 andalso
      Logic.strip_assums_concl goal aconv @{prop True} andalso
      exists (fn t => t aconv @{prop True}) (Logic.strip_assums_hyp goal)
    then () else error "Expected a proved fact, not goal resolution or no-op" end;
val _=check_insert isolated;
val _=check_insert (Context.proof_map
  (Named_Theorems.clear @{named_theorems P2D_instances}) isolated);

val sparse=ctxt
  |> put @{term D12E_reg_token} 3 "after_gap" @{thm TrueI}
  |> put @{term D12E_reg_token} 1 "second" @{thm TrueI}
  |> put @{term D12E_reg_token} 0 "unavailable" @{thm FalseE};
val generated=Unifysl_Proof_Registry.collect sparse [] @{term D12E_reg_token} 0;
val _=if map #1 generated=["second"] then ()
  else error "Present no-op must continue; absent index must stop";

(* Isolated data mutations must be rejected by the same behavioral assertion. *)
val wrong_rule=put @{term P2D_reg_token} 42 "inserted" @{thm FalseE} isolated;
val missing_key=Context.proof_map (Unifysl_Proof_Registry.Data.map
  (Symtab.delete (Unifysl_Proof_Registry.key @{term P2D_reg_token} 42))) isolated;
val _=List.app (fn mutant => if can check_insert mutant then error "Registry mutation survived" else ())
  [wrong_rule,missing_key];
\<close>

end
