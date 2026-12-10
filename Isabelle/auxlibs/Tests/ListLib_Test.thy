theory ListLib_Test
  imports AUXLib.ListLib
begin

lemma remove_all_contract:
  "EqDec_Operations.remove_eqdec Z_eqdec (1::int) [1, 2, 1, 3] = [2, 3]"
  by (simp add: EqDec_Operations.remove_eqdec_def Z_eqdec_def)

lemma recursive_decisions_contract:
  "EqDec_Operations.inb Z_eqdec (2::int) [1, 2, 3]
   \<and> EqDec_Operations.incl_dec Z_eqdec [1, 2] [2, 3, 1]
   \<and> EqDec_Operations.NoDup_dec Z_eqdec [1, 2, 3]
   \<and> \<not> EqDec_Operations.NoDup_dec Z_eqdec [1, 2, 1]"
  by (simp add: Z_eqdec_def EqDec_Operations.inb.simps
      EqDec_Operations.NoDup_dec.simps EqDec_Operations.In_dec_def
      EqDec_Operations.incl_dec_def)

lemma decision_correctness_contract:
  "list_eq_dec Z_eqdec xs ys \<longleftrightarrow> xs = ys"
  by (rule list_eq_dec_correct[OF Z_eqdec_valid])

definition always_true_decision :: "int eq_decision" where
  "always_true_decision = \<lparr>eq_dec = (\<lambda>_ _. True)\<rparr>"

definition always_false_decision :: "int eq_decision" where
  "always_false_decision = \<lparr>eq_dec = (\<lambda>_ _. False)\<rparr>"

lemma operation_dictionaries_are_not_merged:
  "EqDec_Operations.inb always_true_decision 1 [2]"
  "\<not> EqDec_Operations.inb always_false_decision 1 [2]"
  by (simp_all add: EqDec_Operations.inb.simps
      always_true_decision_def always_false_decision_def)

ML \<open>
  val list_decision_operation_definitions =
    [@{thm EqDec_Operations.remove_eqdec_def},
     @{thm EqDec_Operations.In_dec_def},
     @{thm EqDec_Operations.incl_dec_def}]
  val _ =
    if List.all (fn thm => Thm.nprems_of thm = 0)
      list_decision_operation_definitions
    then ()
    else error "a ListLib EqDec operation unexpectedly depends on correctness laws"
\<close>

lemma update_direction_contract:
  "vmap_update_list f [x, y] [a, b] = vmap_update (vmap_update f y b) x a"
  by simp

lemma sublist_bound_contract:
  assumes "upperbound x xs" "0 \<le> lo" "lo \<le> hi" "hi \<le> Zlength xs"
  shows "upperbound x (sublist lo hi xs)"
proof (rule upperbound_sublist_intro[OF assms(2-4)])
  fix i
  assume loi: "lo \<le> i" and ihi: "i < hi"
  have i0: "0 \<le> i" using assms(2) loi by linarith
  have ilen: "i < Zlength xs" using ihi assms(4) by linarith
  show "Znth i xs 0 \<le> x"
    by (rule upperbound_Znth[OF assms(1) i0 ilen])
qed

end
