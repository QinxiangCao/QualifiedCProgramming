theory SetElement
  imports "Proper_Support.Proper_Relations" "HOL-Eisbach.Eisbach"
begin

ML_file "Automation_Term_Rewrite.ML"

locale SetsEle

text \<open>Record types and child locales require global declarations;
  their namespace records the static members of the SetsEle module locale.\<close>
setup \<open>Sign.add_path "SetsEle"\<close>

record ('s, 'res, 'e) PRE_SETS_ELE =
  In_aux :: "'e \<Rightarrow> 's \<Rightarrow> 'res"
  set_transfer_aux :: "('e \<Rightarrow> 'res) \<Rightarrow> 's"

record ('s, 'e) SETS_ELE =
  In :: "'e \<Rightarrow> 's \<Rightarrow> bool"
  set_transfer :: "'s \<Rightarrow> 's"

locale PRE_SETS_ELE_Operations = SetsEle +
  fixes se :: "('s, 'a \<Rightarrow> 'res, 'e) PRE_SETS_ELE"
begin

definition lift_In_aux where
  "lift_In_aux ea X = In_aux se (fst ea) X (snd ea)"

definition lift_set_transfer_aux where
  "lift_set_transfer_aux F = set_transfer_aux se (\<lambda>e a. F (e, a))"

end

setup \<open>Sign.parent_path\<close>

definition Prop_PRE_SETS_ELE ::
  "('a \<Rightarrow> 's, 's, 'a) PRE_SETS_ELE" where
  "Prop_PRE_SETS_ELE =
    \<lparr>In_aux = (\<lambda>a X. X a), set_transfer_aux = (\<lambda>F. F)\<rparr>"

definition lift_PRE_SETS_ELE ::
  "('s, 'a \<Rightarrow> 'res, 'e) PRE_SETS_ELE \<Rightarrow>
   ('s, 'res, 'e \<times> 'a) PRE_SETS_ELE" where
  "lift_PRE_SETS_ELE se =
    \<lparr>In_aux = SetsEle.PRE_SETS_ELE_Operations.lift_In_aux se,
     set_transfer_aux = SetsEle.PRE_SETS_ELE_Operations.lift_set_transfer_aux se\<rparr>"

definition Derived_SETS_ELE ::
  "('s, bool, 'e) PRE_SETS_ELE \<Rightarrow> ('s, 'e) SETS_ELE" where
  "Derived_SETS_ELE se =
    \<lparr>In = In_aux se,
     set_transfer = (\<lambda>X. set_transfer_aux se (\<lambda>e. In_aux se e X))\<rparr>"

lemma lift_In_aux_apply [simp]:
  "SetsEle.PRE_SETS_ELE_Operations.lift_In_aux se (e, a) X = In_aux se e X a"
  by (simp add: SetsEle.PRE_SETS_ELE_Operations.lift_In_aux_def)

lemma lift_set_transfer_aux_apply [simp]:
  "SetsEle.PRE_SETS_ELE_Operations.lift_set_transfer_aux se F = set_transfer_aux se (\<lambda>e a. F (e, a))"
  by (simp add: SetsEle.PRE_SETS_ELE_Operations.lift_set_transfer_aux_def)

lemma Prop_PRE_SETS_ELE_In [simp]:
  "In_aux Prop_PRE_SETS_ELE a X = X a"
  by (simp add: Prop_PRE_SETS_ELE_def)

lemma Derived_SETS_ELE_In [simp]:
  "In (Derived_SETS_ELE se) = In_aux se"
  by (simp add: Derived_SETS_ELE_def)

method SETS_ELE_unfold1 =
  (simp add: lift_PRE_SETS_ELE_def Prop_PRE_SETS_ELE_def Derived_SETS_ELE_def)

method test_SETS_ELE_unit = (succeed)

method SETS_ELE_In_simplify =
  (simp add: SetsEle.PRE_SETS_ELE_Operations.lift_In_aux_def lift_PRE_SETS_ELE_def Prop_PRE_SETS_ELE_def
    Derived_SETS_ELE_def)

method SETS_ELE_In_simplify_rec = (SETS_ELE_In_simplify)
method unfold_In_in_goal_tac = (SETS_ELE_In_simplify)
method unfold_In_in_hypo_tac uses H =
  (insert H; SETS_ELE_In_simplify)

method SETS_ELE_transfer_aux_simplify =
  (simp add: SetsEle.PRE_SETS_ELE_Operations.lift_set_transfer_aux_def lift_PRE_SETS_ELE_def
    Prop_PRE_SETS_ELE_def Derived_SETS_ELE_def)

method SETS_ELE_transfer_aux_simplify_rec = (SETS_ELE_transfer_aux_simplify)
method SETS_ELE_transfer_simplify_func = (SETS_ELE_transfer_aux_simplify)
method SETS_ELE_transfer_simplify = (SETS_ELE_transfer_aux_simplify)

ML \<open>
structure QCP_SetElement_Automation =
struct
  val high_level_rules = ["Derived_SETS_ELE_In", "Prop_PRE_SETS_ELE_In"];
  val unfold_rules =
    ["SetsEle.PRE_SETS_ELE_Operations.lift_In_aux_def", "SetsEle.PRE_SETS_ELE_Operations.lift_set_transfer_aux_def",
     "lift_PRE_SETS_ELE_def", "Prop_PRE_SETS_ELE_def",
     "Derived_SETS_ELE_def"];

  fun simplify ctxt term =
    term
    |> QCP_SimpleC_Term_Rewrite.rewrite_with ctxt high_level_rules
    |> QCP_SimpleC_Term_Rewrite.rewrite_with ctxt unfold_rules;

  val simplify_rec = simplify;
  val transfer_simplify = simplify;
  val SETS_ELE_In_simplify_rec = simplify_rec;
  val SETS_ELE_transfer_simplify_func = transfer_simplify;
  val unfold_In_in_goal_tac = simplify_rec;
  val unfold_In_in_hypo_tac = simplify_rec;
end
\<close>

end
