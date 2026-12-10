theory P040_81A_plug_in_proof_lib imports P040_81A_plug_in_goal begin

lemma prefix_snoc__stack_transitions:
  fixes xs :: "int list" and i :: int
  assumes "0 \<le> i" "i < Zlength xs"
  shows "sublist 0 (i+1) xs = sublist 0 i xs @ [Znth i xs 0]"
proof -
  have bound: "nat i < length xs" using assms by simp
  show ?thesis using assms bound
    by (simp add: sublist_def Znth_def nat_add_distrib take_Suc_conv_app_nth)
qed
end
