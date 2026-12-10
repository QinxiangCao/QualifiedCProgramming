theory undirected_basic
  imports reachable_restricted
begin

context UndirectedGraph
begin

lemma step_sym': "step g x y \<Longrightarrow> step g y x"
  unfolding step_def using step_sym by blast

context
  fixes gvalid :: "'g \<Rightarrow> bool"
  assumes SU: "StepUniqueUndirected pg gvalid"
begin

lemma reachable_sym: "reachable g x y \<Longrightarrow> reachable g y x"
  unfolding reachable_def
  by (induction rule: rtranclp_induct)
    (auto intro: converse_rtranclp_into_rtranclp step_sym')

lemma reachable_without_sym: "reachable_without g e x y \<Longrightarrow> reachable_without g e y x"
  unfolding reachable_without_def
  by (induction rule: rtranclp_induct)
    (auto simp: step_without_def intro: converse_rtranclp_into_rtranclp step_sym)

lemma reachable_gt_sym:
  assumes P: "P x" and R: "reachable_tl P g x y"
  shows "reachable_tl P g y x"
proof -
  have "P y \<and> rtranclp (step_tl P g) y x"
    using R unfolding reachable_tl_def
    by (induction rule: rtranclp_induct)
      (auto simp: step_tl_def intro: P converse_rtranclp_into_rtranclp step_sym')
  then show ?thesis unfolding reachable_tl_def by blast
qed

end

end

context StepUniqueUndirected
begin

lemma step_aux_eunique_l:
  "gvalid g \<Longrightarrow> step_aux g e u x \<Longrightarrow> step_aux g e u y \<Longrightarrow> x = y"
  using step_aux_unique_undirected by blast

lemma step_aux_eunique_r:
  "gvalid g \<Longrightarrow> step_aux g e x v \<Longrightarrow> step_aux g e y v \<Longrightarrow> x = y"
  using step_aux_unique_undirected by blast

end
end
