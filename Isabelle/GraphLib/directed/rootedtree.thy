theory rootedtree
  imports reachable_restricted
begin

locale Forest = StepValid pg + StepUniqueDirected pg gvalid
  for pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool" +
  assumes father_eunique: "gvalid g \<Longrightarrow> step_aux g e1 x1 y \<Longrightarrow>
      step_aux g e2 x2 y \<Longrightarrow> e1 = e2"
    and no_reachable_back_edge: "gvalid g \<Longrightarrow> reachable g x y \<Longrightarrow> \<not> step g y x"

locale RootedTree_Operations = Graph pg
  for pg :: "('g, 'v, 'e) graph_data" + fixes root :: "'g \<Rightarrow> 'v"

locale RootedTree = Forest pg gvalid + RootedTree_Operations pg root
  for pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool" and root :: "'g \<Rightarrow> 'v" +
  assumes root_is_valid: "gvalid g \<Longrightarrow> vvalid g (root g)"
    and root_is_root: "gvalid g \<Longrightarrow> vvalid g x \<Longrightarrow> reachable g (root g) x"

context Graph
begin

definition offspring :: "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "offspring g = reachable g"

definition nearest_common_ancester :: "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "nearest_common_ancester g x y z \<longleftrightarrow> offspring g x y \<and> offspring g x z \<and>
    (\<forall>w. offspring g x w \<longrightarrow> w \<noteq> x \<longrightarrow> \<not> (offspring g w y \<and> offspring g w z))"

definition brothers :: "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool" where
  "brothers g x y z \<longleftrightarrow> y \<noteq> z \<and> step g x y \<and> step g x z"

definition isleaf :: "'g \<Rightarrow> 'v \<Rightarrow> bool" where
  "isleaf g x \<longleftrightarrow> (\<forall>y. \<not> step g x y)"

end

context Forest
begin
context
  fixes g :: 'g
  assumes G: "gvalid g"
begin

lemma father_vunique:
  assumes X: "step g x1 y" and Y: "step g x2 y"
  shows "x1 = x2"
proof -
  obtain e1 e2 where E1: "step_aux g e1 x1 y" and E2: "step_aux g e2 x2 y"
    using X Y unfolding step_def by blast
  have "e1 = e2" by (rule father_eunique[OF G E1 E2])
  then show ?thesis using step_aux_unique[OF G E1] E2 by blast
qed

lemma real_offspring:
  "offspring g y w \<Longrightarrow> y \<noteq> w \<Longrightarrow> \<exists>z. step g y z \<and> offspring g z w"
  unfolding offspring_def using reachable_1n by blast
lemma one_reachable_down_up:
  assumes R: "offspring g x z" and S: "step g y z" and N: "x \<noteq> z"
  shows "offspring g x y"
proof -
  have "rtranclp (step g) x z" using R unfolding offspring_def reachable_def .
  then obtain w where W: "reachable g x w" "step g w z"
    using N by (cases rule: rtranclp.cases) (auto simp: reachable_def)
  have "w = y" by (rule father_vunique[OF W(2) S])
  then show ?thesis using W(1) unfolding offspring_def by simp
qed

lemma offspring_one_reachable:
  assumes X: "offspring g x z" and Y: "offspring g y z"
  shows "offspring g y x \<or> offspring g x y"
proof -
  have R: "rtranclp (step g) x z" using X unfolding offspring_def reachable_def .
  have "\<And>y. offspring g y z \<Longrightarrow> offspring g y x \<or> offspring g x y"
    using R
  proof (induction rule: rtranclp_induct)
    case base then show ?case by simp
  next
    case (step a b)
    show ?case
    proof (cases "y = b")
      case True then show ?thesis using step.hyps
        by (auto simp: offspring_def reachable_def intro: rtranclp.rtrancl_into_rtrancl)
    next
      case False
      have "offspring g y a" by (rule one_reachable_down_up[OF step.prems step.hyps(2) False])
      then show ?thesis by (rule step.IH)
    qed
  qed
  then show ?thesis using Y .
qed

lemma offspring_partial_order:
  assumes X: "offspring g x y" and Y: "offspring g y x"
  shows "x = y"
proof (rule ccontr)
  assume N: "x \<noteq> y"
  obtain z where S: "step g x z" and Z: "offspring g z y"
    using real_offspring[OF X N] by blast
  have "reachable g z x" using reachable_trans Z Y unfolding offspring_def by blast
  then show False using no_reachable_back_edge[OF G] S by blast
qed

lemma no_edge_refl: "step g x y \<Longrightarrow> \<not> step g y x"
  using no_reachable_back_edge[OF G] step_rt by blast

lemma no_multiple_edge:
  "step_aux g e1 x y \<Longrightarrow> step_aux g e2 x y \<Longrightarrow> e1 = e2"
  by (rule father_eunique[OF G])

lemma no_self_loop: "\<not> step_aux g e x x"
  using no_reachable_back_edge[OF G, of x x]
  by (auto simp: reachable_def step_def)

lemma offspring_not_father: "offspring g x y \<Longrightarrow> \<not> step g y x"
  unfolding offspring_def by (rule no_reachable_back_edge[OF G])

lemma reachable_without_step_offspring1:
  assumes E: "step_aux g e x y" and R: "offspring g y z"
  shows "reachable_without g e y z"
  using R unfolding offspring_def reachable_def reachable_without_def
proof (induction rule: rtranclp_induct)
  case base then show ?case by simp
next
  case (step a b)
  obtain f where F: "step_aux g f a b" using step.hyps(2) unfolding step_def by blast
  have NE: "f \<noteq> e"
  proof
    assume "f = e"
    then have "a = x" using step_aux_unique[OF G E] F by blast
    then have "reachable g y x" using step.hyps(1) unfolding reachable_def by simp
    then show False using no_reachable_back_edge[OF G] step_trivial[OF E] by blast
  qed
  show ?case by (rule rtranclp.rtrancl_into_rtrancl[OF step.IH])
    (use F NE in \<open>auto simp: step_without_def\<close>)
qed

lemma reachable_without_step_offspring2:
  assumes E: "step_aux g e x y" and R: "offspring g z x"
  shows "reachable_without g e z x"
  using R unfolding offspring_def reachable_def reachable_without_def
proof (induction rule: converse_rtranclp_induct)
  case base then show ?case by simp
next
  case (step a b)
  obtain f where F: "step_aux g f a b" using step.hyps(1) unfolding step_def by blast
  have NE: "f \<noteq> e"
  proof
    assume "f = e"
    then have "b = y" using step_aux_unique[OF G E] F by blast
    then have "reachable g y x" using step.hyps(2) unfolding reachable_def by simp
    then show False using no_reachable_back_edge[OF G] step_trivial[OF E] by blast
  qed
  show ?case by (rule converse_rtranclp_into_rtranclp[OF _ step.IH])
    (use F NE in \<open>auto simp: step_without_def\<close>)
qed

lemma step_minimal:
  assumes S: "step g x y" and X: "offspring g x z" and Y: "offspring g z y"
  shows "z = x \<or> z = y"
proof (cases "z = y")
  case True then show ?thesis by simp
next
  case False
  have "offspring g z x" by (rule one_reachable_down_up[OF Y S False])
  then show ?thesis using offspring_partial_order X by blast
qed

lemma one_reachable_up_down:
  assumes S: "step g x y" and XZ: "offspring g x z" and N: "x \<noteq> z"
    and ZW: "offspring g z w" and YW: "offspring g y w"
  shows "offspring g y z"
proof -
  have "offspring g y z \<or> offspring g z y" using offspring_one_reachable[OF ZW YW] .
  then show ?thesis using step_minimal[OF S XZ] N
    by (auto simp: offspring_def reachable_def)
qed

lemma step_subtree_pair:
  assumes ZW: "step g z w" and XW: "offspring g x w"
    and YX: "step g y x" and ZY: "offspring g z y"
  shows "w = x \<and> y = z"
proof -
  have XEQ: "x = w"
  proof (rule ccontr)
    assume N: "x \<noteq> w"
    have XZ: "offspring g x z" by (rule one_reachable_down_up[OF XW ZW N])
    have ZX: "offspring g z x" using ZY YX reachable_step_reachable unfolding offspring_def by blast
    have "x = z" using offspring_partial_order[OF XZ ZX] .
    then show False using offspring_not_father[OF ZY] YX by simp
  qed
  have "y = z" using father_vunique[OF YX] ZW XEQ by blast
  then show ?thesis using XEQ by simp
qed

lemma nearest_coancester_exist':
  assumes XY: "offspring g x y" and XZ: "offspring g x z"
  shows "\<exists>w. nearest_common_ancester g w y z"
proof -
  have R: "rtranclp (step g) x y" using XY unfolding offspring_def reachable_def .
  show ?thesis using R XZ
  proof (induction arbitrary: z rule: converse_rtranclp_induct)
    case base
    have M: "\<And>w. offspring g y w \<Longrightarrow> w \<noteq> y \<Longrightarrow>
      \<not> (offspring g w y \<and> offspring g w z)"
      using offspring_partial_order by blast
    show ?case using base.prems M
      by (intro exI[where x=y]) (auto simp: nearest_common_ancester_def offspring_def reachable_def)
  next
    case (step a b)
    have BY: "offspring g b y" using step.hyps(2) unfolding offspring_def reachable_def .
    show ?case
    proof (cases "offspring g b z")
      case True then show ?thesis by (rule step.IH)
    next
      case False
      have AY: "offspring g a y" using step.hyps step_reachable_reachable
        unfolding offspring_def reachable_def by blast
      have M: "\<And>w. offspring g a w \<Longrightarrow> w \<noteq> a \<Longrightarrow>
        \<not> (offspring g w y \<and> offspring g w z)"
      proof -
        fix w
        assume AW: "offspring g a w" and N: "w \<noteq> a"
        show "\<not> (offspring g w y \<and> offspring g w z)"
        proof
          assume W: "offspring g w y \<and> offspring g w z"
          have C: "offspring g b w \<or> offspring g w b"
            using offspring_one_reachable[OF BY] W by blast
          have "offspring g b z"
            using C W step_minimal[OF step.hyps(1) AW] N reachable_trans
            unfolding offspring_def by blast
          then show False using False by contradiction
        qed
      qed
      show ?thesis using AY step.prems M
        by (intro exI[where x=a]) (simp add: nearest_common_ancester_def)
    qed
  qed
qed

end
end

context Graph
begin
lemma nearest_coancester_symmetric:
  "nearest_common_ancester g x y z \<Longrightarrow> nearest_common_ancester g x z y"
  unfolding nearest_common_ancester_def by blast

end

context Forest
begin
context
  fixes g :: 'g
  assumes G: "gvalid g"
begin

lemma nearest_common_ancester_unique:
  "nearest_common_ancester g x1 y z \<Longrightarrow> nearest_common_ancester g x2 y z \<Longrightarrow> x1 = x2"
  using offspring_one_reachable[OF G]
  unfolding nearest_common_ancester_def by blast

end
end

context Graph
begin
lemma brothers_sym: "brothers g x y z \<Longrightarrow> brothers g x z y"
  unfolding brothers_def by blast
end

context Forest
begin
context
  fixes g :: 'g
  assumes G: "gvalid g"
begin

lemma brothers_not_offspring:
  assumes B: "brothers g z x y"
  shows "\<not> offspring g x y"
proof
  assume R: "offspring g x y"
  have X: "step g z x" and Y: "step g z y" and N: "x \<noteq> y"
    using B unfolding brothers_def by blast+
  have "offspring g x z" by (rule one_reachable_down_up[OF G R Y N])
  then show False using offspring_not_father[OF G] X by blast
qed

lemma brother_ancester_relation:
  assumes B: "brothers g x y z"
  shows "nearest_common_ancester g x y z"
proof -
  have N: "y \<noteq> z" and XY: "step g x y" and XZ: "step g x z"
    using B unfolding brothers_def by blast+
  have "\<And>w. offspring g x w \<Longrightarrow> w \<noteq> x \<Longrightarrow>
    \<not> (offspring g w y \<and> offspring g w z)"
    using step_minimal[OF G XY] step_minimal[OF G XZ] N by blast
  then show ?thesis using step_rt[OF XY] step_rt[OF XZ] unfolding nearest_common_ancester_def offspring_def by blast
qed

end
end

context RootedTree
begin
context
  fixes g :: 'g and listV :: "'g \<Rightarrow> 'v list"
  assumes G: "gvalid g" and FG: "FiniteGraph pg listV gvalid"
begin
interpretation FG: FiniteGraph pg listV gvalid by fact

lemma listV_not_empty: "listV g \<noteq> []"
  using FG.finite_vertices[OF G root_is_valid[OF G]] by auto

end
end

context Graph
begin

inductive num_of_offspring :: "'g \<Rightarrow> 'v \<Rightarrow> 'v list \<Rightarrow> nat \<Rightarrow> bool" for g where
  num_of_offspring_nil: "num_of_offspring g u [] 0"
| num_of_offspring_cons_reacheable: "reachable g u a \<Longrightarrow> num_of_offspring g u l n \<Longrightarrow>
    num_of_offspring g u (a # l) (Suc n)"
| num_of_offspring_cons_no_reachable: "\<not> reachable g u a \<Longrightarrow> num_of_offspring g u l n \<Longrightarrow>
    num_of_offspring g u (a # l) n"

lemma isabelle_offspring_count:
  "num_of_offspring g x l n \<longleftrightarrow> n = length (filter (reachable g x) l)"
proof
  assume "num_of_offspring g x l n"
  then show "n = length (filter (reachable g x) l)"
    by (induction rule: num_of_offspring.induct) auto
next
  assume N: "n = length (filter (reachable g x) l)"
  have "num_of_offspring g x l (length (filter (reachable g x) l))"
    by (induction l) (auto intro: num_of_offspring.intros)
  then show "num_of_offspring g x l n" using N by simp
qed

lemma num_of_offspring_le_on_step:
  assumes S: "step g x y" and N: "num_of_offspring g y l n" and M: "num_of_offspring g x l m"
  shows "n \<le> m"
proof -
  have H: "\<And>a. reachable g y a \<Longrightarrow> reachable g x a"
    by (rule step_reachable_reachable[OF S])
  have F: "filter (reachable g y) (filter (reachable g x) l) = filter (reachable g y) l"
    using H by (auto simp: filter_filter intro!: filter_cong)
  have "length (filter (reachable g y) l) \<le> length (filter (reachable g x) l)"
    using length_filter_le[of "reachable g y" "filter (reachable g x) l"] F by simp
  then show ?thesis using N M unfolding isabelle_offspring_count by simp
qed

end

context Forest
begin
context
  fixes g :: 'g
  assumes G: "gvalid g"
begin

lemma num_of_offspring_lt_on_step:
  assumes S: "step g x y" and X: "x \<in> set l"
    and N: "num_of_offspring g y l n" and M: "num_of_offspring g x l m"
  shows "n < m"
proof -
  have H: "\<And>a. reachable g y a \<Longrightarrow> reachable g x a"
    by (rule step_reachable_reachable[OF S])
  have F: "filter (reachable g y) (filter (reachable g x) l) = filter (reachable g y) l"
    using H by (auto simp: filter_filter intro!: filter_cong)
  have IN: "x \<in> set (filter (reachable g x) l)" using X by (simp add: reachable_def)
  have NY: "\<not> reachable g y x" using no_reachable_back_edge[OF G] S by blast
  have "length (filter (reachable g y) (filter (reachable g x) l)) < length (filter (reachable g x) l)"
    by (rule length_filter_less[where P="reachable g y" and xs="filter (reachable g x) l"
      and x=x, OF IN NY])
  then show ?thesis using N M F unfolding isabelle_offspring_count by simp
qed

context
  fixes listV :: "'g \<Rightarrow> 'v list"
  assumes FG: "FiniteGraph pg listV gvalid"
begin
interpretation FG: FiniteGraph pg listV gvalid by fact

lemma num_of_offspring_lt_for_graph:
  "step g x y \<Longrightarrow> num_of_offspring g y (listV g) n \<Longrightarrow>
    num_of_offspring g x (listV g) m \<Longrightarrow> n < m"
  by (rule num_of_offspring_lt_on_step)
    (auto intro: FG.finite_vertices[OF G] dest: step_vvalid)

end
end
end

context Graph
begin

lemma non_leaf_has_positive_offspring_num:
  "step g x y \<Longrightarrow> y \<in> set l \<Longrightarrow> \<not> num_of_offspring g x l 0"
  unfolding isabelle_offspring_count using step_rt
  by (auto simp: filter_empty_conv)

lemma num_of_offspring_is_bounded:
  "\<exists>bound. \<forall>x n. num_of_offspring g x l n \<longrightarrow> n \<le> bound"
  by (intro exI[where x="length l"]) (simp add: isabelle_offspring_count)

lemma num_of_offspring_exists: "\<exists>n. num_of_offspring g x l n"
  by (simp add: isabelle_offspring_count)

end

context RootedTree
begin
context
  fixes g :: 'g and listV :: "'g \<Rightarrow> 'v list"
  assumes G: "gvalid g" and FG: "FiniteGraph pg listV gvalid"
begin

lemma parent_relation_is_well_founded: "wfP (\<lambda>x y. step g y x)"
proof -
  let ?rank = "\<lambda>x. length (filter (reachable g x) (listV g))"
  have D: "\<And>x y. step g y x \<Longrightarrow> ?rank x < ?rank y"
    by (rule num_of_offspring_lt_for_graph[OF G FG]) (simp_all add: isabelle_offspring_count)
  have "wf {(x,y). step g y x}"
    by (rule wf_subset[OF wf_measure[of ?rank]]) (use D in auto)
  then show ?thesis by (simp add: wfp_def)
qed

theorem rooted_tree_induction_bottom_up:
  assumes S: "\<And>v. (\<And>u. step g v u \<Longrightarrow> P u) \<Longrightarrow> P v"
  shows "P v"
  by (rule wfp_induct[OF parent_relation_is_well_founded]) (auto intro: S)

end

context
  fixes g :: 'g
  assumes G: "gvalid g"
begin

theorem rooted_tree_induction_top_down:
  assumes B: "P (root g)" and S: "\<And>x y. P x \<Longrightarrow> step g x y \<Longrightarrow> P y"
    and V: "vvalid g v"
  shows "P v"
  using root_is_root[OF G V] unfolding reachable_def
  by (induction rule: rtranclp_induct) (auto intro: B S)

end
end

end
