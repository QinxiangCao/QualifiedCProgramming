theory dfstree
  imports rootedtree
begin

context Graph
begin

definition dfn_valid :: "'g \<Rightarrow> ('v \<Rightarrow> nat) \<Rightarrow> bool" where
  "dfn_valid dfstree dfn \<longleftrightarrow> (\<forall>x y. step dfstree x y \<longrightarrow> dfn x < dfn y)"

context
  fixes dfstree :: 'g and dfn :: "'v \<Rightarrow> nat"
  assumes D: "dfn_valid dfstree dfn"
begin

lemma dfn_valid_offspring:
  assumes "offspring dfstree x y"
  shows "dfn x \<le> dfn y"
  using assms unfolding offspring_def reachable_def
proof (induction rule: rtranclp_induct)
  case base then show ?case by simp
next
  case (step a b)
  have "dfn a < dfn b" using D step.hyps(2) unfolding dfn_valid_def by blast
  then show ?case using step.IH by arith
qed

lemma dfn_valid_offspring':
  assumes N: "x \<noteq> y" and R: "offspring dfstree x y"
  shows "dfn x < dfn y"
proof -
  have "x = y \<or> dfn x < dfn y"
    using R unfolding offspring_def reachable_def
  proof (induction rule: rtranclp_induct)
    case base then show ?case by simp
  next
    case (step a b)
    have "dfn a < dfn b" using D step.hyps(2) unfolding dfn_valid_def by blast
    then show ?case using step.IH by (auto intro: less_trans)
  qed
  then show ?thesis using N by blast
qed

lemma offspring_reachable_gt:
  assumes "offspring dfstree x y"
  shows "reachable_dfn_gt dfn (dfn x) dfstree x y"
  using assms unfolding offspring_def reachable_def reachable_dfn_gt_def reachable_tl_def
proof (induction rule: rtranclp_induct)
  case base then show ?case by simp
next
  case (step a b)
  have A: "dfn x \<le> dfn a"
    using dfn_valid_offspring step.hyps(1) unfolding offspring_def reachable_def by blast
  have B: "dfn a < dfn b" using D step.hyps(2) unfolding dfn_valid_def by blast
  show ?case by (rule rtranclp.rtrancl_into_rtrancl[OF step.IH])
    (use step.hyps(2) A B in \<open>auto simp: step_tl_def\<close>)
qed

end
end
end
