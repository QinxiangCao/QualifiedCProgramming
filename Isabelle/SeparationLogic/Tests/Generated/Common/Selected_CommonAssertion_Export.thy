theory Selected_CommonAssertion_Export
  imports Selected_CommonAssertion_Interface_Test Selected_CommonAssertion_Repair_Test Selected_CommonAssertion_Rename_Test
    Selected_CommonAssertion_Automation_Core_Test
    Selected_CommonAssertion_Vector_Injection_Test
    Selected_CommonAssertion_Subst_Test
    Selected_CommonAssertion_Forwarding_Test
begin
method_setup application_exact_state = \<open>Args.prop >> (fn expected => fn _ =>
  Method.CONTEXT_METHOD (fn _ => Method.RUNTIME (fn (ctxt, st) =>
    if Thm.term_of (Thm.cprem_of st 1) aconv expected
    then Seq.single (Seq.Result (ctxt, st))
    else error "application ordered proof state changed")))\<close>

lemma subst_public_scalar:
  "(x::nat)=y \<Longrightarrow> x=y"
  apply subst_eqs
  apply (subst_exact_goal "(y::nat)=y")
  by (rule HOL.refl)

lemma subst_public_list:
  "(a::nat)#xs=b#ys \<Longrightarrow> a=b \<and> xs=ys"
  apply subst_list_fixture_binding
  apply subst_eqs
  apply (subst_exact_goal "(b::nat)=b \<and> (ys::nat list)=ys")
  by (rule HOL.conjI; rule HOL.refl)

lemma goal_apply_false_premise: "False \<Longrightarrow> True"
  by (rule HOL.TrueI)

lemma goal_apply_rejects_partial:
  "True"
  apply (expect_core_failure \<open>Goal_apply rule: goal_apply_false_premise\<close>)
  by (rule HOL.TrueI)

lemma goal_apply_exact:
  "True"
  by (Goal_apply rule: HOL.TrueI)

context
  fixes P Q S :: "'m set"
    and J :: "'m \<Rightarrow> 'm \<Rightarrow> 'm \<Rightarrow> bool"
  assumes EQ: "DerivedNamesSig.logic_equiv P Q"
begin
lemma application_equiv_forward:
  "DerivedNamesSig.derivable1 P Q"
  apply (sep_apply rule: EQ)
  by (rule qcp_automation_derivable1_refl)

lemma application_equiv_left:
  "DerivedNamesSig.derivable1 (DerivedNamesSig.sepcon J P S)
    (DerivedNamesSig.sepcon J Q S)"
  apply (sep_apply_left rule: EQ)
  apply (exact_state "DerivedNamesSig.derivable1 (DerivedNamesSig.sepcon J Q S)
    (DerivedNamesSig.sepcon J Q S)")
  by (rule qcp_automation_derivable1_refl)

lemma application_equiv_right:
  "DerivedNamesSig.derivable1 (DerivedNamesSig.sepcon J P S)
    (DerivedNamesSig.sepcon J Q S)"
  apply (sep_apply_right rule: EQ)
  apply (exact_state "DerivedNamesSig.derivable1 (DerivedNamesSig.sepcon J P S)
    (DerivedNamesSig.sepcon J P S)")
  by (rule qcp_automation_derivable1_refl)

lemma application_wrong_left:
  "DerivedNamesSig.derivable1 S S"
  apply (expect_core_failure \<open>sep_apply_left rule: EQ\<close>)
  by (rule qcp_automation_derivable1_refl)

lemma application_right_conjunction:
  "DerivedNamesSig.derivable1 (DerivedNamesSig.andp P S) (DerivedNamesSig.andp Q S)"
  apply (sep_apply_right rule: EQ)
  apply (application_exact_state "DerivedNamesSig.derivable1
    (DerivedNamesSig.andp P S) (DerivedNamesSig.andp P S)")
  by (rule qcp_automation_derivable1_refl)

lemma application_wrong_conjunction:
  "DerivedNamesSig.derivable1 (DerivedNamesSig.andp S S) (DerivedNamesSig.andp S S)"
  apply (expect_core_failure \<open>sep_apply_right rule: EQ\<close>)
  by (rule qcp_automation_derivable1_refl)

lemma application_wrong_right:
  "DerivedNamesSig.derivable1 S S"
  apply (expect_core_failure \<open>sep_apply_right rule: EQ\<close>)
  by (rule qcp_automation_derivable1_refl)

lemma application_unrelated_fact:
  "DerivedNamesSig.derivable1 P P"
  apply (expect_core_failure \<open>sep_apply rule: HOL.TrueI\<close>)
  by (rule qcp_automation_derivable1_refl)
end

context
  fixes P Q :: "'m set" and A B :: bool
  assumes step: "A \<Longrightarrow> B \<Longrightarrow> DerivedNamesSig.logic_equiv P Q"
    and a: A and b: B
begin
lemma application_cut_order:
  "DerivedNamesSig.derivable1 P Q"
  apply (sep_apply rule: step)
  apply (application_exact_state "A \<Longrightarrow> B \<Longrightarrow> DerivedNamesSig.derivable1 Q Q")
  apply (rule qcp_automation_derivable1_refl)
  apply (application_exact_state "A \<Longrightarrow> B")
  apply (rule b)
  apply (application_exact_state "A")
  by (rule a)
end

context
  fixes P Q :: "nat \<Rightarrow> 'm set" and A :: "nat \<Rightarrow> bool"
  assumes step: "\<And>n. A n \<Longrightarrow> DerivedNamesSig.logic_equiv (P n) (Q n)"
    and a: "A 3"
begin
lemma application_quantified_parameter:
  "DerivedNamesSig.derivable1 (P 3) (Q 3)"
  apply (sep_apply rule: step)
  apply (application_exact_state "A 3 \<Longrightarrow> DerivedNamesSig.derivable1 (Q 3) (Q 3)")
  apply (rule qcp_automation_derivable1_refl)
  apply (application_exact_state "A 3")
  by (rule a)
end

context
  fixes P R :: "'m set" and B :: bool
  assumes pure_fact: "DerivedNamesSig.derivable1 P (DerivedNamesSig.coq_prop B)"
    and finish: "DerivedNamesSig.derivable1 (DerivedNamesSig.andp (DerivedNamesSig.coq_prop B) P) R"
begin
lemma prop_application_retains_precondition:
  "DerivedNamesSig.derivable1 P R"
  apply (prop_apply rule: pure_fact)
  apply (application_exact_state "DerivedNamesSig.derivable1
    (DerivedNamesSig.andp (DerivedNamesSig.coq_prop B) P) R")
  by (rule finish)

lemma prop_application_rejects_spatial_rule:
  "DerivedNamesSig.derivable1 P P"
  apply (expect_core_failure \<open>prop_apply rule: qcp_automation_derivable1_refl[of P]\<close>)
  by (rule qcp_automation_derivable1_refl)

lemma prop_application_explicit:
  "DerivedNamesSig.derivable1 P R"
  apply (prop_apply_p rule: pure_fact)
  apply (application_exact_state "DerivedNamesSig.derivable1
    (DerivedNamesSig.andp (DerivedNamesSig.coq_prop B) P) R")
  by (rule finish)
end


end
