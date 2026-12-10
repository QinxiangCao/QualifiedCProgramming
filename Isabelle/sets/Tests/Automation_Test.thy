theory Automation_Test
  imports SetsClass.SetsClass
begin

locale Trace_Observation_Context = Trace_Accumulator
  "((@) :: int list \<Rightarrow> int list \<Rightarrow> int list)" "([] :: int list)"

lemma concrete_trace_concat_contract:
  assumes left: "R (0::nat) [1::int] 1"
    and right: "S 1 [2::int] 2"
  shows "trace_concat (@) R S 0 [1, 2] 2"
  unfolding trace_concat_def
  by (rule exI[where x=1], rule exI[where x="[1]"],
      rule exI[where x="[2]"]; use assms in simp)

lemma concrete_trace_identity_contract:
  "trace_id ([] :: int list) (3::nat) [] 3"
  by (simp add: trace_id_def)

lemma sets_unfold_registered:
  "Sets.lift_full full a = full"
  by (sets_unfold)

lemma Sets_unfold_registered:
  "Sets.lift_empty empty a = empty"
  by (Sets_unfold)

lemma sets_unfold1_registered:
  "Sets.lift_prop_inj prop_inj P a = prop_inj P"
  by (sets_unfold1; rule refl)

lemma Sets_unfold1_hypothesis:
  assumes H: "Sets.lift_full full a = full"
  shows "Sets.lift_full full a = full"
  using H by (sets_unfold)

lemma sets_unfold_contract:
  "Sets.lift_full full a = full"
  by sets_unfold

lemma Sets_unfold_contract:
  "Sets.lift_empty empty a = empty"
  by Sets_unfold

lemma sets_unfold1_contract:
  "Sets.lift_prop_inj prop_inj P a = prop_inj P"
  by (sets_unfold1; rule refl)

lemma Sets_unfold1_contract:
  "Sets.lift_union union X Y a = union (X a) (Y a)"
  by (Sets_unfold1; rule refl)

lemma sets_unfold_in_contract:
  assumes H: "y = Sets.lift_full full a"
  shows "y = full"
  apply (sets_unfold_in H: H)
  apply assumption
  done

lemma Sets_unfold_in_contract:
  assumes H: "y = Sets.lift_empty empty a"
  shows "y = empty"
  apply (Sets_unfold_in H: H)
  apply assumption
  done

lemma sets_unfold1_in_contract:
  assumes H: "y = Sets.lift_prop_inj prop_inj P a"
  shows "y = prop_inj P"
  apply (sets_unfold1_in H: H)
  apply assumption
  done

lemma Sets_unfold1_in_contract:
  assumes H: "z = Sets.lift_union union X Y a"
  shows "z = union (X a) (Y a)"
  apply (Sets_unfold1_in H: H)
  apply assumption
  done

lemma sets_unfold_expected_failure:
  "P \<or> Q \<Longrightarrow> Q \<or> P"
  by (fails \<open>sets_unfold\<close>, blast)

lemma Sets_unfold_expected_failure:
  "P \<or> Q \<Longrightarrow> Q \<or> P"
  by (fails \<open>Sets_unfold\<close>, blast)

lemma sets_unfold1_expected_failure:
  "P \<or> Q \<Longrightarrow> Q \<or> P"
  by (fails \<open>sets_unfold1\<close>, blast)

lemma Sets_unfold1_expected_failure:
  "P \<or> Q \<Longrightarrow> Q \<or> P"
  by (fails \<open>Sets_unfold1\<close>, blast)

lemma sets_unfold_in_expected_failure:
  assumes H: P
  shows P
  by (fails \<open>sets_unfold_in H: H\<close>, fact)

lemma Sets_unfold_in_expected_failure:
  assumes H: P
  shows P
  by (fails \<open>Sets_unfold_in H: H\<close>, fact)

lemma sets_unfold1_in_expected_failure:
  assumes H: P
  shows P
  by (fails \<open>sets_unfold1_in H: H\<close>, fact)

lemma Sets_unfold1_in_expected_failure:
  assumes H: P
  shows P
  by (fails \<open>Sets_unfold1_in H: H\<close>, fact)

lemma transitivity_method_registered:
  assumes "rtranclp R x y" "rtranclp R y z"
  shows "rtranclp R x z"
  by (transitivity_nn y; fact)

lemma etransitivity_nn_registered:
  assumes "rtranclp R x y" "rtranclp R y z"
  shows "rtranclp R x z"
  by (etransitivity_nn; fact)

lemma transitivity_1n_registered:
  assumes "R x y" "rtranclp R y z"
  shows "rtranclp R x z"
  by (transitivity_1n y; fact)

lemma etransitivity_1n_registered:
  assumes "R x y" "rtranclp R y z"
  shows "rtranclp R x z"
  by (etransitivity_1n; fact)

lemma transitivity_n1_registered:
  assumes "rtranclp R x y" "R y z"
  shows "rtranclp R x z"
  by (transitivity_n1 y; fact)

lemma etransitivity_n1_registered:
  assumes "rtranclp R x y" "R y z"
  shows "rtranclp R x z"
  by (etransitivity_n1; fact)

lemma transitivity_nn_contract:
  assumes xy: "rtranclp R x y" and yz: "rtranclp R y z"
  shows "rtranclp R x z"
  by (transitivity_nn y; fact)

lemma binary_closure_bridge_contract:
  "Binary_RELS_Closure.clos_refl_trans R x y \<longleftrightarrow> rtranclp R x y"
  by (rule binary_clos_refl_trans_rtranclp)

context Trace_Observation_Context
begin

lemma transitivity_nn_three_contract:
  fixes source middle target :: nat
    and y1 y2 trace :: "int list"
    and step :: "nat \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> bool"
  assumes split: "y1 @ y2 = trace"
    and left: "Trace_RELS_Closure.clos_refl_trans step source y1 middle"
    and right: "Trace_RELS_Closure.clos_refl_trans step middle y2 target"
  shows "Trace_RELS_Closure.clos_refl_trans step source trace target"
  apply (Trace_Accumulator.transitivity_nn_three middle y1 y2)
  apply (rule split)
  apply (rule left)
  apply (rule right)
  done

lemma transitivity_1n_three_contract:
  fixes source middle target :: nat
    and y1 y2 trace :: "int list"
    and step :: "nat \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> bool"
  assumes split: "y1 @ y2 = trace"
    and left: "step source y1 middle"
    and right: "Trace_RELS_Closure.clos_refl_trans step middle y2 target"
  shows "Trace_RELS_Closure.clos_refl_trans step source trace target"
  apply (Trace_Accumulator.transitivity_1n_three middle y1 y2)
  apply (rule split)
  apply (rule left)
  apply (rule right)
  done

lemma transitivity_n1_three_contract:
  fixes source middle target :: nat
    and y1 y2 trace :: "int list"
    and step :: "nat \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> bool"
  assumes split: "y1 @ y2 = trace"
    and left: "Trace_RELS_Closure.clos_refl_trans step source y1 middle"
    and right: "step middle y2 target"
  shows "Trace_RELS_Closure.clos_refl_trans step source trace target"
  apply (Trace_Accumulator.transitivity_n1_three middle y1 y2)
  apply (rule split)
  apply (rule left)
  apply (rule right)
  done

lemma etransitivity_nn_accumulated_contract:
  fixes source middle target :: nat
    and y1 y2 trace :: "int list"
    and step :: "nat \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> bool"
  assumes "y1 @ y2 = trace"
    "Trace_RELS_Closure.clos_refl_trans step source y1 middle"
    "Trace_RELS_Closure.clos_refl_trans step middle y2 target"
  shows "Trace_RELS_Closure.clos_refl_trans step source trace target"
  by (etransitivity_nn; fact)

lemma etransitivity_1n_accumulated_contract:
  fixes source middle target :: nat
    and y1 y2 trace :: "int list"
    and step :: "nat \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> bool"
  assumes "y1 @ y2 = trace"
    "step source y1 middle"
    "Trace_RELS_Closure.clos_refl_trans step middle y2 target"
  shows "Trace_RELS_Closure.clos_refl_trans step source trace target"
  by (etransitivity_1n; fact)

lemma etransitivity_n1_accumulated_contract:
  fixes source middle target :: nat
    and y1 y2 trace :: "int list"
    and step :: "nat \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> bool"
  assumes "y1 @ y2 = trace"
    "Trace_RELS_Closure.clos_refl_trans step source y1 middle"
    "step middle y2 target"
  shows "Trace_RELS_Closure.clos_refl_trans step source trace target"
  by (etransitivity_n1; fact)

lemma accumulated_transitivity_requires_observation_shape:
  fixes closure :: "nat \<Rightarrow> int list \<Rightarrow> nat \<Rightarrow> bool"
    and source middle target :: nat and y1 y2 trace :: "int list"
  assumes H: "closure source trace target"
  shows "closure source trace target"
  apply (fails \<open>transitivity_nn_three middle y1 y2\<close>)
  apply (rule H)
  done

end

lemma etransitivity_nn_contract:
  assumes xy: "rtranclp R x y" and yz: "rtranclp R y z"
  shows "rtranclp R x z"
  by (etransitivity_nn; fact)

lemma transitivity_1n_contract:
  assumes xy: "R x y" and yz: "rtranclp R y z"
  shows "rtranclp R x z"
  by (transitivity_1n y; fact)

lemma etransitivity_1n_contract:
  assumes xy: "R x y" and yz: "rtranclp R y z"
  shows "rtranclp R x z"
  by (etransitivity_1n; fact)

lemma transitivity_n1_contract:
  assumes xy: "rtranclp R x y" and yz: "R y z"
  shows "rtranclp R x z"
  by (transitivity_n1 y; fact)

lemma etransitivity_n1_contract:
  assumes xy: "rtranclp R x y" and yz: "R y z"
  shows "rtranclp R x z"
  by (etransitivity_n1; fact)

end
