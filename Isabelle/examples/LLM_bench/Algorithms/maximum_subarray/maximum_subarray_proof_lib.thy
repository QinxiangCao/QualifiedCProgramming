theory maximum_subarray_proof_lib imports maximum_subarray_goal begin

lemma suffix_upper__maximum_subarray:
  fixes l :: "int list" and i n cur :: int
  assumes "1 \<le> i" "i < n" "Zlength l = n" "n \<le> 100000"
    "MaxSuffixSumPrefix l i cur" "list_all ((\<ge>) (10000::int)) l"
  shows "max_Z (Znth i l 0) (cur + Znth i l 0) \<le> 1000000000"
proof -
  have bounds: "0 \<le> i" "i + 1 \<le> Zlength l" using assms by linarith+
  have step: "MaxSuffixSumPrefix l (i + 1) (max_Z (Znth i l 0) (cur + Znth i l 0))"
    by (rule MaxSuffixSumPrefix_step[OF bounds assms(5)])
  have upper: "upperbound 10000 l"
    using assms(6) by (simp add: upperbound_set_iff list_all_iff)
  have elems: "\<forall>k. 0 \<le> k \<and> k < n \<longrightarrow> Znth k l 0 \<le> 10000"
    using upper assms(3) by (auto intro: upperbound_Znth)
  have idx: "0 \<le> i + 1 \<and> i + 1 \<le> n" using assms by linarith
  have len: "n \<le> Zlength l" using assms by simp
  show ?thesis by (rule MaxSuffixSumPrefix_upper_bound[OF idx len assms(4) elems step])
qed
end
