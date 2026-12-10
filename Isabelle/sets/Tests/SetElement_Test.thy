theory SetElement_Test
  imports SetsClass.SetElementProperties
begin

lemma prop_membership_roundtrip:
  "In_aux (Prop_PRE_SETS_ELE :: ('a \<Rightarrow> bool, bool, 'a) PRE_SETS_ELE) a X = X a"
  by (simp add: Prop_PRE_SETS_ELE_def)

lemma lifted_membership_keeps_pair_order:
  "In_aux (lift_PRE_SETS_ELE se) (e, a) X = In_aux se e X a"
  by (simp add: lift_PRE_SETS_ELE_def SetsEle.PRE_SETS_ELE_Operations.lift_In_aux_def)

context SetsEle.PRE_SETS_ELE_Operations
begin

lemma implicit_lift_fields:
  "lift_In_aux (e,a) X = In_aux se e X a"
  "lift_set_transfer_aux F = set_transfer_aux se (\<lambda>e a. F (e,a))"
  by (simp_all add: lift_In_aux_def lift_set_transfer_aux_def)

end

ML \<open>
  val _ = List.app (fn th => if Thm.nprems_of th = 0 then ()
    else error "element lift unexpectedly requires laws")
    [@{thm SetsEle.PRE_SETS_ELE_Operations.lift_In_aux_def},
     @{thm SetsEle.PRE_SETS_ELE_Operations.lift_set_transfer_aux_def}]
\<close>

definition direct_element :: "(bool, unit) SETS_ELE" where
  "direct_element = \<lparr>In = (\<lambda>_ X. X), set_transfer = id\<rparr>"

definition inverse_element :: "(bool, unit) SETS_ELE" where
  "inverse_element = \<lparr>In = (\<lambda>_ X. \<not> X), set_transfer = id\<rparr>"

lemma distinct_membership_instances:
  "SETS_ELE_Properties direct_element (\<longrightarrow>)"
  "SETS_ELE_Properties inverse_element (\<lambda>X Y. Y \<longrightarrow> X)"
  by (auto simp: SETS_ELE_Properties_def Proper_def respectful_def direct_element_def inverse_element_def)

lemma cannot_exchange_instance_laws:
  "\<not> SETS_ELE_Properties inverse_element (\<longrightarrow>)"
  unfolding SETS_ELE_Properties_def Proper_def respectful_def inverse_element_def
  by auto

context
  fixes se :: "('s, 'e) SETS_ELE"
    and inc :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes law: "SETS_ELE_Properties se inc"
begin
lemma shared_membership_rule:
  "inc X Y \<Longrightarrow> In se e X \<Longrightarrow> In se e Y"
  by (rule Sets_In_mono[OF law, proper_rule, OF refl])
end

ML \<open>
val ctxt = Proof_Context.init_global @{theory};
val _ = List.app (fn n => let val t = Proof_Context.get_thm ctxt n
  in if Thm.nprems_of t = 0 andalso null (Thm.hyps_of t) then ()
     else error ("Element operation acquired laws: " ^ n) end)
  ["PRE_SETS_ELE_Properties_def", "SETS_ELE_Properties_def"];
\<close>

end
