theory bfs_dist
  imports reachable_basic
begin

context Graph
begin

inductive path_of_len :: "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> nat \<Rightarrow> bool" for g where
  pol_0: "path_of_len g u u 0"
| pol_S: "path_of_len g u w d \<Longrightarrow> step g w v \<Longrightarrow> path_of_len g u v (Suc d)"

definition bfs_dist :: "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> nat \<Rightarrow> bool" where
  "bfs_dist g src v d \<longleftrightarrow> path_of_len g src v d \<and>
    (\<forall>d'. path_of_len g src v d' \<longrightarrow> d \<le> d')"

definition bfs_dist_le :: "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> nat \<Rightarrow> bool" where
  "bfs_dist_le g src v d \<longleftrightarrow> (\<exists>d'. bfs_dist g src v d' \<and> d' \<le> d)"

lemma path_of_len_0_eq: "path_of_len g u v 0 \<Longrightarrow> v = u"
  by (cases rule: path_of_len.cases) auto

lemma bfs_dist_src_0: "bfs_dist g src src 0"
  by (simp add: bfs_dist_def pol_0)

lemma bfs_dist_0_iff_src: "bfs_dist g src v 0 \<longleftrightarrow> v = src"
  using bfs_dist_src_0 path_of_len_0_eq unfolding bfs_dist_def by blast

lemma bfs_dist_le_0_iff_src: "bfs_dist_le g src v 0 \<longleftrightarrow> v = src"
  by (simp add: bfs_dist_le_def bfs_dist_0_iff_src)

lemma path_of_len_S_inv:
  "path_of_len g u v (Suc d) \<Longrightarrow> \<exists>w. path_of_len g u w d \<and> step g w v"
  by (cases rule: path_of_len.cases) auto

lemma path_of_len_min:
  assumes H: "path_of_len g src v n"
  shows "\<exists>d. bfs_dist g src v d \<and> d \<le> n"
proof -
  let ?d = "LEAST d. path_of_len g src v d"
  have D: "path_of_len g src v ?d"
    by (rule LeastI[where P="path_of_len g src v" and k=n, OF H])
  have M: "\<And>k. path_of_len g src v k \<Longrightarrow> ?d \<le> k"
    by (rule Least_le[where P="path_of_len g src v"])
  show ?thesis using D M H unfolding bfs_dist_def by blast
qed

lemma path_of_len_reachable: "path_of_len g u v d \<Longrightarrow> reachable g u v"
  by (induction rule: path_of_len.induct)
    (auto simp: reachable_def intro: rtranclp.rtrancl_into_rtrancl)

lemma reachable_path_of_len:
  assumes "reachable g src v"
  shows "\<exists>d. path_of_len g src v d"
  using assms unfolding reachable_def
  by (induction rule: rtranclp_induct) (auto intro: pol_0 pol_S)

lemma reachable_iff_bfs_dist: "reachable g src v \<longleftrightarrow> (\<exists>d. bfs_dist g src v d)"
  using reachable_path_of_len path_of_len_min path_of_len_reachable
  unfolding bfs_dist_def by blast

lemma bfs_dist_unique: "bfs_dist g src v d1 \<Longrightarrow> bfs_dist g src v d2 \<Longrightarrow> d1 = d2"
  unfolding bfs_dist_def by (meson antisym)

lemma bfs_dist_le_of_dist:
  "bfs_dist g src v d' \<Longrightarrow> d' \<le> d \<Longrightarrow> bfs_dist_le g src v d"
  unfolding bfs_dist_le_def by blast

lemma bfs_dist_not_le_lt:
  "bfs_dist g src v d \<Longrightarrow> d' < d \<Longrightarrow> \<not> bfs_dist_le g src v d'"
  unfolding bfs_dist_le_def using bfs_dist_unique by fastforce

lemma bfs_dist_S_pred:
  assumes D: "bfs_dist g src v (Suc d)"
  shows "\<exists>u. bfs_dist g src u d \<and> step g u v"
proof -
  obtain u where P: "path_of_len g src u d" and S: "step g u v"
    using D path_of_len_S_inv unfolding bfs_dist_def by blast
  have M: "\<And>k. path_of_len g src u k \<Longrightarrow> d \<le> k"
    using D pol_S[OF _ S] unfolding bfs_dist_def by fastforce
  show ?thesis using P M S unfolding bfs_dist_def by blast
qed

lemma bfs_dist_no_layer_succ:
  "(\<And>v. \<not> bfs_dist g src v d) \<Longrightarrow> \<not> bfs_dist g src v (Suc d)"
  using bfs_dist_S_pred by blast

lemma bfs_dist_no_layer_ge:
  assumes "d \<le> k" and "\<And>v. \<not> bfs_dist g src v d"
  shows "\<not> bfs_dist g src v k"
proof -
  have H: "\<forall>v. \<not> bfs_dist g src v (d + n)" for n
  proof (induction n)
    case 0
    then show ?case using assms(2) by simp
  next
    case (Suc n)
    have "\<And>v. \<not> bfs_dist g src v (Suc (d + n))"
      by (rule bfs_dist_no_layer_succ) (use Suc.IH in blast)
    then show ?case by simp
  qed
  show ?thesis using H[of "k-d"] assms(1) by simp
qed

lemma bfs_dist_le_S_inv:
  "bfs_dist_le g src v (Suc d) \<Longrightarrow> bfs_dist_le g src v d \<or> bfs_dist g src v (Suc d)"
  unfolding bfs_dist_le_def by (metis le_Suc_eq)

end

context
  fixes pg :: "('g, 'v, 'e) graph_data" and g :: 'g and src :: 'v
  assumes SV: "StepValid pg" and SRC: "vvalid pg g src"
begin
interpretation SV: StepValid pg by fact

lemma bfs_dist_vvalid:
  assumes "Graph.bfs_dist pg g src v d"
  shows "vvalid pg g v"
  using assms SRC SV.reachable_vvalid SV.path_of_len_reachable
  unfolding SV.bfs_dist_def by (cases "src = v") auto

end

context Graph
begin

lemma finite_bfs_dist_bound_list:
  "\<exists>dmax. \<forall>v d. v \<in> set l \<longrightarrow> bfs_dist g src v d \<longrightarrow> d \<le> dmax"
proof (induction l)
  case Nil then show ?case by simp
next
  case (Cons a l)
  obtain m where M: "\<And>v d. v \<in> set l \<Longrightarrow> bfs_dist g src v d \<Longrightarrow> d \<le> m"
    using Cons.IH by blast
  show ?case
  proof (cases "\<exists>d. bfs_dist g src a d")
    case True
    then obtain da where D: "bfs_dist g src a da" by blast
    show ?thesis using M bfs_dist_unique[OF _ D]
      by (intro exI[where x="max da m"]) (fastforce intro: order_trans[OF _ max.cobounded2])
  next
    case False then show ?thesis using M by auto
  qed
qed

end

context
  fixes pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool"
    and listV :: "'g \<Rightarrow> 'v list" and g :: 'g and src :: 'v
  assumes SV: "StepValid pg" and FG: "FiniteGraph pg listV gvalid"
    and G: "gvalid g" and SRC: "vvalid pg g src"
begin
interpretation SV: StepValid pg by fact
interpretation FG: FiniteGraph pg listV gvalid by fact

lemma finite_bfs_dist_bound:
  "\<exists>dmax. \<forall>v d. Graph.bfs_dist pg g src v d \<longrightarrow> d \<le> dmax"
  using SV.finite_bfs_dist_bound_list[of "listV g" g src]
    FG.finite_vertices[OF G] bfs_dist_vvalid[OF SV SRC] by blast

end
end
