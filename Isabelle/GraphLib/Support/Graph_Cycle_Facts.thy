theory Graph_Cycle_Facts
  imports tree
begin

context Destruct1nPath
begin

lemma isabelle_cycle_delete_connected:
  assumes SU: "StepUniqueUndirected pg gvalid" and UG: "UndirectedGraph pg" and H: "gvalid h"
    and ADD: "addEdge pg pg i h x y a" and N: "\<not> evalid i a"
    and P: "is_simple_epath h z p z" and IN: "a \<in> set p" and C: "connected h"
  shows "connected i"
proof -
  interpret SU: StepUniqueUndirected pg gvalid by fact
  interpret ADD: addEdge pg pg i h x y a by fact
  obtain q where Q: "is_simple_epath i x q y"
    using addEdge2_cycle_without_new_edge_simple[OF SU UG H N ADD P IN] by blast
  have VQ: "valid_epath i x q y" using Q unfolding is_simple_epath_def by blast
  have REV: "valid_epath i y (rev q) x" by (rule valid_epath_rev[OF UG VQ])
  have XY: "reachable i x y" by (rule valid_epath_reachable[OF VQ])
  have YX: "reachable i y x" by (rule valid_epath_reachable[OF REV])
  have E: "step_aux h a x y" by (rule addEdge2_new_step_uv[OF ADD])
  have STEP: "\<And>u v. step h u v \<Longrightarrow> reachable i u v"
  proof -
    fix u v assume "step h u v"
    then obtain e where S: "step_aux h e u v" unfolding step_def by blast
    show "reachable i u v"
    proof (cases "e = a")
      case True
      have S': "step_aux h a u v" using S True by simp
      show ?thesis using SU.step_aux_unique_undirected[OF H S' E] XY YX by blast
    next
      case False
      have "step_aux i e u v" by (rule addEdge2_keep_step[OF ADD S False])
      then show ?thesis by (rule step_trivial[THEN step_rt])
    qed
  qed
  have REACH: "\<And>u v. reachable h u v \<Longrightarrow> reachable i u v"
  proof -
    fix u v assume R: "reachable h u v"
    show "reachable i u v" using R unfolding reachable_def
    proof (induction rule: rtranclp_induct)
      case base then show ?case by simp
    next
      case (step a b)
      have AB: "rtranclp (step i) a b" using STEP[OF step.hyps(2)] unfolding reachable_def .
      show ?case by (rule rtranclp_trans[OF step.IH AB])
    qed
  qed
  show ?thesis unfolding connected_def
  proof (intro allI impI)
    fix u v assume U: "vvalid i u" and V: "vvalid i v"
    have UH: "vvalid h u" and VH: "vvalid h v" using U V ADD.addEdge_vvalid by blast+
    have "reachable h u v" using C UH VH unfolding connected_def by blast
    then show "reachable i u v" by (rule REACH)
  qed
qed

lemma isabelle_cycle_cross_edge:
  assumes SU: "StepUniqueUndirected pg gvalid" and UG: "UndirectedGraph pg" and H: "gvalid h"
    and U: "Cut u" and V: "\<not> Cut v" and E: "step_aux h e u v"
    and IN: "e \<in> set p" and P: "is_simple_epath h u p u"
  shows "\<exists>x y a. Cut x \<and> \<not> Cut y \<and> step_aux h a x y \<and> a \<in> set p \<and> a \<noteq> e"
proof -
  interpret SU: StepUniqueUndirected pg gvalid by fact
  obtain l1 l2 where EQ: "p = l1 @ e # l2" using IN by (auto dest: split_list)
  have VP: "valid_epath h u (l1 @ e # l2) u" and DP: "distinct (l1 @ e # l2)"
    using P EQ unfolding is_simple_epath_def by auto
  obtain z where PRE: "valid_epath h u l1 z" and REST: "valid_epath h z (e # l2) u"
    using valid_epath_app_inv[OF VP] by blast
  obtain w where EW: "step_aux h e z w" and POST: "valid_epath h w l2 u"
    using valid_epath_cons_inv[OF REST] by blast
  have C: "(u = z \<and> v = w) \<or> (u = w \<and> z = v)"
    by (rule SU.step_aux_unique_undirected[OF H E EW])
  have N1: "e \<notin> set l1" and N2: "e \<notin> set l2" using DP by auto
  show ?thesis
  proof (cases "z = u \<and> w = v")
    case True
    have PV: "valid_epath h v l2 u" using POST True by simp
    have REV: "valid_epath h u (rev l2) v" by (rule valid_epath_rev[OF UG PV])
    obtain x y a where X: "Cut x" and Y: "\<not> Cut y" and A: "step_aux h a x y" and L: "a \<in> set (rev l2)"
      using valid_epath_cross[where P=Cut, OF U V REV] by blast
    show ?thesis using X Y A L EQ N2 by auto
  next
    case False
    then have ZV: "z = v" using C by blast
    have PV: "valid_epath h u l1 v" using PRE ZV by simp
    obtain x y a where X: "Cut x" and Y: "\<not> Cut y" and A: "step_aux h a x y" and L: "a \<in> set l1"
      using valid_epath_cross[where P=Cut, OF U V PV] by blast
    show ?thesis using X Y A L EQ N1 by auto
  qed
qed

end
end
