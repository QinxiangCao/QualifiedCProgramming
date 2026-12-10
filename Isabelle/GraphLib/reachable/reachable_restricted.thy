theory reachable_restricted
  imports reachable_basic
begin

context Graph
begin

definition step_without :: "'g \<Rightarrow> 'e \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "step_without g e x y \<longleftrightarrow> (\<exists>e0. step_aux g e0 x y \<and> e \<noteq> e0)"

definition reachable_without :: "'g \<Rightarrow> 'e \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "reachable_without g e x y \<longleftrightarrow> rtranclp (step_without g e) x y"

definition is_bridge :: "'g \<Rightarrow> 'e \<Rightarrow> bool" where
  "is_bridge g e \<longleftrightarrow> (\<forall>x y. step_aux g e x y \<longrightarrow> \<not> reachable_without g e x y)"

lemma step_without_rt: "step_without g e x y \<Longrightarrow> reachable_without g e x y"
  unfolding reachable_without_def by (rule r_into_rtranclp)

definition step_tl :: "('v \<Rightarrow> bool) \<Rightarrow> 'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "step_tl P g x y \<longleftrightarrow> step g x y \<and> P y"

definition reachable_tl :: "('v \<Rightarrow> bool) \<Rightarrow> 'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "reachable_tl P g x y \<longleftrightarrow> rtranclp (step_tl P g) x y"

lemma step_tl_rt: "step_tl P g x y \<Longrightarrow> reachable_tl P g x y"
  unfolding reachable_tl_def by (rule r_into_rtranclp)

lemma reachable_gt_reachable: "reachable_tl P g x y \<Longrightarrow> reachable g x y"
  unfolding reachable_tl_def reachable_def
  by (rule rtranclp_mono[THEN predicate2D]) (auto simp: step_tl_def)

definition reachable_dfn_gt :: "('v \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> 'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "reachable_dfn_gt P z g x y \<longleftrightarrow> reachable_tl (\<lambda>t. P t \<ge> z) g x y"

lemma reachable_gt_mono:
  "n1 \<ge> n2 \<Longrightarrow> reachable_dfn_gt dfn n1 g x y \<Longrightarrow> reachable_dfn_gt dfn n2 g x y"
  unfolding reachable_dfn_gt_def reachable_tl_def
  by (rule rtranclp_mono[THEN predicate2D]) (auto simp: step_tl_def)

definition step_in_eset :: "'g \<Rightarrow> ('e \<Rightarrow> bool) \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "step_in_eset g eset x y \<longleftrightarrow> (\<exists>e. step_aux g e x y \<and> eset e)"

definition reachable_in_eset :: "'g \<Rightarrow> ('e \<Rightarrow> bool) \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "reachable_in_eset g eset x y \<longleftrightarrow> rtranclp (step_in_eset g eset) x y"

lemma step_in_eset_emptyset: "\<not> step_in_eset g (\<lambda>_. False) x y"
  by (simp add: step_in_eset_def)

lemma reachable_in_eset_emptyset:
  "reachable_in_eset g (\<lambda>_. False) x y \<Longrightarrow> x = y"
  unfolding reachable_in_eset_def
  by (induction rule: rtranclp_induct) (auto simp: step_in_eset_def)

lemma step_in_eset_rt: "step_in_eset g eset x y \<Longrightarrow> reachable_in_eset g eset x y"
  unfolding reachable_in_eset_def by (rule r_into_rtranclp)

lemma reachable_in_eset_weaken:
  "(\<And>e. eset1 e \<Longrightarrow> eset2 e) \<Longrightarrow> reachable_in_eset g eset1 x y \<Longrightarrow>
    reachable_in_eset g eset2 x y"
  unfolding reachable_in_eset_def
  by (rule rtranclp_mono[THEN predicate2D]; fastforce simp: step_in_eset_def)

end

context UndirectedGraph
begin

lemma step_in_eset_sym: "step_in_eset g eset x y \<Longrightarrow> step_in_eset g eset y x"
  unfolding step_in_eset_def using step_sym by blast

lemma reachable_in_eset_sym:
  assumes "reachable_in_eset g eset x y"
  shows "reachable_in_eset g eset y x"
  using assms unfolding reachable_in_eset_def
  by (induction rule: rtranclp_induct)
    (auto intro: converse_rtranclp_into_rtranclp step_in_eset_sym)

end

context Graph
begin
lemma reachable_in_eset_trans:
  "reachable_in_eset g eset x y \<Longrightarrow> reachable_in_eset g eset y z \<Longrightarrow>
    reachable_in_eset g eset x z"
  unfolding reachable_in_eset_def by (rule rtranclp_trans)
end
end
