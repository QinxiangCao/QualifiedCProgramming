theory tree
  imports subgraph vpath undirected_basic
begin

locale Tree_Operations = Path_Operations pg pd
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data" +
  fixes tree :: "'g \<Rightarrow> bool"

locale Tree = Path pg pd + Tree_Operations pg pd tree
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and tree :: "'g \<Rightarrow> bool" +
  assumes tree_connected: "tree g \<Longrightarrow> connected g"
    and tree_no_curcuit: "tree g \<Longrightarrow> \<not> (\<exists>u p. p \<noteq> [] \<and> is_simple_epath g u p u)"
    and tree_decide: "connected g \<Longrightarrow> \<not> (\<exists>u p. p \<noteq> [] \<and> is_simple_epath g u p u) \<Longrightarrow> tree g"

context Tree
begin
lemma addEdge_tree_connected:
  assumes SV: "StepValid pg" and G1: "gvalid g1" and VU: "vvalid g1 u"
    and ADD: "addEdge pg pg g1 g2 u v e" and T: "tree g1"
  shows "connected g2"
proof -
  interpret ADD: addEdge pg pg g1 g2 u v e by fact
  have M: "step g1 \<le> step g2" using ADD.addEdge_step_aux unfolding step_def by blast
  have R: "\<And>x y. reachable g1 x y \<Longrightarrow> reachable g2 x y"
    unfolding reachable_def by (rule rtranclp_mono[THEN predicate2D, OF M])
  have C: "\<And>x y. vvalid g1 x \<Longrightarrow> vvalid g1 y \<Longrightarrow> reachable g2 x y"
    using tree_connected[OF T] R unfolding connected_def by blast
  have UV: "step g2 u v" and VU': "step g2 v u" using ADD.addEdge_step_aux unfolding step_def by blast+
  have C2: "\<And>x. vvalid g2 x \<Longrightarrow> vvalid g1 x \<or> x = v"
    using ADD.addEdge_vvalid VU by blast
  show ?thesis unfolding connected_def
  proof (intro allI impI)
    fix x y assume X: "vvalid g2 x" and Y: "vvalid g2 y"
    show "reachable g2 x y"
      using C2[OF X] C2[OF Y] C[OF _ VU] C[OF VU] C UV VU'
        reachable_step_reachable step_reachable_reachable
      by (metis reachable_def rtranclp.rtrancl_refl)
  qed
qed
end

context Destruct1nPath
begin
context
  fixes tree :: "'g \<Rightarrow> bool"
  assumes TR: "Tree pg pd tree"
begin
interpretation T: Tree pg pd tree by fact

lemma addEdge_tree_no_curcuit:
  assumes SV: "StepValid pg" and UG: "UndirectedGraph pg"
    and VU: "vvalid g1 u" and NV: "\<not> vvalid g1 v" and NE: "\<not> evalid g1 e"
    and ADD: "addEdge pg pg g1 g2 u v e" and TREE: "tree g1"
  shows "\<not> (\<exists>x p. p \<noteq> [] \<and> is_simple_epath g2 x p x)"
proof
  assume "\<exists>x p. p \<noteq> [] \<and> is_simple_epath g2 x p x"
  then obtain x p where N: "p \<noteq> []" and P: "is_simple_epath g2 x p x" by blast
  have E: "e \<notin> set p" by (rule addEdge_simple_cycle_not_in_new_edge[OF ADD SV NV UG NE VU P])
  have W: "valid_epath g1 x p x"
    by (rule addEdge_valid_epath_new_to_old[OF ADD _ E]) (use P in \<open>simp add: is_simple_epath_def\<close>)
  have "is_simple_epath g1 x p x" using W P unfolding is_simple_epath_def by blast
  then show False using T.tree_no_curcuit[OF TREE] N by blast
qed

theorem addEdge_tree:
  assumes SV: "StepValid pg" and UG: "UndirectedGraph pg" and G1: "gvalid g1"
    and VU: "vvalid g1 u" and NV: "\<not> vvalid g1 v" and NE: "\<not> evalid g1 e"
    and ADD: "addEdge pg pg g1 g2 u v e" and TREE: "tree g1"
  shows "tree g2"
  by (rule T.tree_decide)
    (rule T.addEdge_tree_connected[where gvalid=gvalid, OF SV G1 VU ADD TREE],
     rule addEdge_tree_no_curcuit[OF SV UG VU NV NE ADD TREE])

lemma deleteLeaf_tree_connected:
  assumes SV: "StepValid pg" and UG: "UndirectedGraph pg" and SU: "StepUniqueUndirected pg gvalid"
    and G2: "gvalid g2" and NV: "\<not> vvalid g1 v" and NE: "\<not> evalid g1 e"
    and ADD: "addEdge pg pg g1 g2 u v e" and TREE: "tree g2"
  shows "connected g1"
proof -
  interpret ADD: addEdge pg pg g1 g2 u v e by fact
  show ?thesis unfolding connected_def
  proof (intro allI impI)
    fix x y assume X: "vvalid g1 x" and Y: "vvalid g1 y"
    have X2: "vvalid g2 x" and Y2: "vvalid g2 y" using X Y ADD.addEdge_vvalid by blast+
    have R: "reachable g2 x y" using T.tree_connected[OF TREE] X2 Y2 unfolding connected_def by blast
    obtain p where P: "valid_epath g2 x p y" using reachable_valid_epath[OF R] by blast
    obtain q where Q: "is_simple_epath g2 x q y" using valid_epath_simple_directed[OF SU G2 P] by blast
    have XV: "x \<noteq> v" and YV: "y \<noteq> v" using X Y NV by blast+
    have N: "e \<notin> set q" by (rule addEdge_simple_epath_old_endpoints_not_in_new_edge[OF ADD SV NV UG NE XV YV Q])
    have W: "valid_epath g1 x q y"
      by (rule addEdge_valid_epath_new_to_old[OF ADD _ N]) (use Q in \<open>simp add: is_simple_epath_def\<close>)
    show "reachable g1 x y" by (rule valid_epath_reachable[OF W])
  qed
qed

lemma deleteLeaf_tree_no_curcuit:
  assumes ADD: "addEdge pg pg g1 g2 u v e" and TREE: "tree g2"
  shows "\<not> (\<exists>x p. p \<noteq> [] \<and> is_simple_epath g1 x p x)"
proof
  assume "\<exists>x p. p \<noteq> [] \<and> is_simple_epath g1 x p x"
  then obtain x p where N: "p \<noteq> []" and P: "is_simple_epath g1 x p x" by blast
  have W: "valid_epath g2 x p x" by (rule addEdge_valid_epath_old_to_new[OF ADD])
    (use P in \<open>simp add: is_simple_epath_def\<close>)
  have "is_simple_epath g2 x p x" using W P unfolding is_simple_epath_def by blast
  then show False using T.tree_no_curcuit[OF TREE] N by blast
qed

theorem deleteLeaf_tree:
  assumes SV: "StepValid pg" and UG: "UndirectedGraph pg" and SU: "StepUniqueUndirected pg gvalid"
    and G2: "gvalid g2" and NV: "\<not> vvalid g1 v" and NE: "\<not> evalid g1 e"
    and ADD: "addEdge pg pg g1 g2 u v e" and TREE: "tree g2"
  shows "tree g1"
  by (rule T.tree_decide)
    (rule deleteLeaf_tree_connected[OF SV UG SU G2 NV NE ADD TREE],
     rule deleteLeaf_tree_no_curcuit[OF ADD TREE])

end
end

context SinglePath
begin
lemma no_self_loop:
  assumes TR: "Tree pg pd tree" and TG: "tree g"
  shows "\<not> step_aux g e u u"
proof
  interpret T: Tree pg pd tree by fact
  assume E: "step_aux g e u u"
  have "is_simple_epath g u [e] u" using valid_epath_single[OF E]
    by (simp add: is_simple_epath_def)
  then show False using T.tree_no_curcuit[OF TG] by blast
qed
end

context PathComposition
begin
lemma no_multiple_edge:
  assumes UG: "UndirectedGraph pg" and TR: "Tree pg pd tree" and TG: "tree g"
    and E1: "step_aux g e1 u v" and E2: "step_aux g e2 u v"
  shows "e1 = e2"
proof (rule ccontr)
  interpret U: UndirectedGraph pg by fact
  interpret T: Tree pg pd tree by fact
  assume N: "e1 \<noteq> e2"
  have R: "step_aux g e2 v u" by (rule U.step_sym[OF E2])
  have P: "valid_epath g u [e1,e2] u" using valid_epath_cons[OF E1 valid_epath_single[OF R]] by simp
  have "is_simple_epath g u [e1,e2] u" using P N by (simp add: is_simple_epath_def)
  then show False using T.tree_no_curcuit[OF TG] by blast
qed
end

context Destruct1nPath
begin
context
  fixes tree :: "'g \<Rightarrow> bool" and gvalid :: "'g \<Rightarrow> bool" and g :: 'g
  assumes TR: "Tree pg pd tree" and SU: "StepUniqueUndirected pg gvalid"
    and UG: "UndirectedGraph pg" and G: "gvalid g" and TG: "tree g"
begin
interpretation T: Tree pg pd tree by fact
interpretation SU: StepUniqueUndirected pg gvalid by fact

lemma tree_edge_is_bridge:
  assumes E: "step_aux g e u v"
  shows "\<not> reachable_without g e u v"
proof
  assume "reachable_without g e u v"
  then obtain p where P: "valid_epath g u p v" and N: "e \<notin> set p"
    using reachable_without_valid_epath by blast
  have F: "list_all (\<lambda>a. a \<noteq> e) p" using N by (auto simp: list_all_iff)
  have EX: "\<exists>q. is_simple_epath g u q v \<and> list_all (\<lambda>a. a \<noteq> e) q"
  proof (rule valid_epath_simple_Forall)
    fix a x1 y1 x2 y2
    assume A: "step_aux g a x1 y1" and B: "step_aux g a x2 y2"
    show "(x1 = x2 \<and> y1 = y2) \<or> (x1 = y2 \<and> x2 = y1)"
      by (rule SU.step_aux_unique_undirected[OF G A B])
  next
    show "valid_epath g u p v" by (rule P)
  next
    show "list_all (\<lambda>a. a \<noteq> e) p" by (rule F)
  qed
  obtain q where Q: "is_simple_epath g u q v" and NQ: "list_all (\<lambda>a. a \<noteq> e) q" using EX by blast
  have VQ: "valid_epath g u q v" and DQ: "distinct q" using Q unfolding is_simple_epath_def by auto
  have REV: "valid_epath g v (rev q) u" by (rule valid_epath_rev[OF UG VQ])
  have LOOP: "valid_epath g u (e # rev q) u" by (rule valid_epath_cons[OF E REV])
  have "is_simple_epath g u (e # rev q) u" using LOOP DQ NQ
    by (auto simp: is_simple_epath_def list_all_iff)
  then show False using T.tree_no_curcuit[OF TG] by blast
qed

theorem tree_one_simple_epath:
  assumes P1: "is_simple_epath g u p1 v" and P2: "is_simple_epath g u p2 v"
  shows "p1 = p2"
  using P1 P2
proof (induction p1 arbitrary: u v p2)
  case Nil
  have UV: "u = v" using Nil.prems(1) valid_epath_nil_inv unfolding is_simple_epath_def by blast
  have "p2 = []" using T.tree_no_curcuit[OF TG] Nil.prems(2) UV by blast
  then show ?case by simp
next
  case (Cons e q1)
  have V1: "valid_epath g u (e # q1) v" and D1: "distinct (e # q1)"
    using Cons.prems(1) unfolding is_simple_epath_def by auto
  have V2: "valid_epath g u p2 v" and D2: "distinct p2"
    using Cons.prems(2) unfolding is_simple_epath_def by auto
  obtain w where E1: "step_aux g e u w" and Q1: "valid_epath g w q1 v"
    using valid_epath_cons_inv[OF V1] by blast
  have IN: "e \<in> set p2"
  proof (rule ccontr)
    assume N: "e \<notin> set p2"
    have REV: "valid_epath g v (rev q1) w" by (rule valid_epath_rev[OF UG Q1])
    have W: "valid_epath g u (p2 @ rev q1) w" by (rule valid_epath_app[OF V2 REV])
    have NW: "e \<notin> set (p2 @ rev q1)" using N D1 by simp
    have "reachable_without g e u w" by (rule valid_epath_reachable_without[OF W NW])
    then show False using tree_edge_is_bridge[OF E1] by blast
  qed
  obtain l1 l2 where EQ: "p2 = l1 @ e # l2" using IN by (auto dest: split_list)
  have VP: "valid_epath g u (l1 @ e # l2) v" using V2 EQ by simp
  obtain a where A: "valid_epath g u l1 a" and R: "valid_epath g a (e # l2) v"
    using valid_epath_app_inv[OF VP] by blast
  obtain b where E2: "step_aux g e a b" and B: "valid_epath g b l2 v"
    using valid_epath_cons_inv[OF R] by blast
  have C: "(u = a \<and> w = b) \<or> (u = b \<and> a = w)"
    by (rule SU.step_aux_unique_undirected[OF G E1 E2])
  have DL1: "distinct l1" and DL2: "distinct l2" and NL1: "e \<notin> set l1"
    using D2 EQ by (auto simp: distinct_append)
  show ?case
  proof (cases "a = u \<and> b = w")
    case True
    have LOOP: "is_simple_epath g u l1 u" using A DL1 True unfolding is_simple_epath_def by simp
    have NIL: "l1 = []" using T.tree_no_curcuit[OF TG] LOOP by blast
    have S1: "is_simple_epath g w q1 v" using Q1 D1 unfolding is_simple_epath_def by simp
    have S2: "is_simple_epath g w l2 v" using B DL2 True unfolding is_simple_epath_def by simp
    have "q1 = l2" by (rule Cons.IH[OF S1 S2])
    then show ?thesis using NIL EQ by simp
  next
    case False
    then have AB: "a = w" "b = u" using C by blast+
    interpret U: UndirectedGraph pg by fact
    have ER: "step_aux g e w u" by (rule U.step_sym[OF E1])
    have W: "valid_epath g w (e # l1) w"
      by (rule valid_epath_cons[OF ER]) (use A AB in simp)
    have "is_simple_epath g w (e # l1) w" using W DL1 NL1 by (simp add: is_simple_epath_def)
    then show ?thesis using T.tree_no_curcuit[OF TG] by blast
  qed
qed

lemma tree_unique_simple_epath:
  assumes U: "vvalid g u" and V: "vvalid g v"
  shows "\<exists>!p. is_simple_epath g u p v"
proof -
  have R: "reachable g u v" using T.tree_connected[OF TG] U V unfolding connected_def by blast
  obtain p where P: "valid_epath g u p v" using reachable_valid_epath[OF R] by blast
  obtain q where Q: "is_simple_epath g u q v" using valid_epath_simple_directed[OF SU G P] by blast
  show ?thesis
  proof (rule ex1I[where a=q])
    show "is_simple_epath g u q v" by (rule Q)
  next
    fix p assume P: "is_simple_epath g u p v"
    show "p = q" by (rule tree_one_simple_epath[OF P Q])
  qed
qed

lemma isabelle_incident_last:
  assumes P: "is_simple_epath g r p x" and IN: "e \<in> set p" and S: "step_aux g e y x"
  shows "\<exists>q. p = q @ [e]"
proof -
  obtain l1 l2 where EQ: "p = l1 @ e # l2" using IN by (auto dest: split_list)
  have V: "valid_epath g r (l1 @ e # l2) x" and D: "distinct (l1 @ e # l2)"
    using P EQ unfolding is_simple_epath_def by auto
  obtain a where R: "valid_epath g a (e # l2) x" using valid_epath_app_inv[OF V] by blast
  obtain b where E: "step_aux g e a b" and B: "valid_epath g b l2 x"
    using valid_epath_cons_inv[OF R] by blast
  have C: "(a = y \<and> b = x) \<or> (a = x \<and> y = b)"
    by (rule SU.step_aux_unique_undirected[OF G E S])
  have DL: "distinct l2" and N: "e \<notin> set l2" using D by auto
  show ?thesis
  proof (cases "b = x")
    case True
    have LOOP: "is_simple_epath g x l2 x" using B DL True unfolding is_simple_epath_def by simp
    have "l2 = []" using T.tree_no_curcuit[OF TG] LOOP by blast
    then show ?thesis using EQ by auto
  next
    case False
    then have AX: "a = x" using C by blast
    have W: "valid_epath g x (e # l2) x" using R AX by simp
    have "is_simple_epath g x (e # l2) x" using W DL N by (simp add: is_simple_epath_def)
    then show ?thesis using T.tree_no_curcuit[OF TG] by blast
  qed
qed

end
end

context Graph
begin
definition is_leaf :: "'g \<Rightarrow> 'v \<Rightarrow> bool" where
  "is_leaf g v \<longleftrightarrow> (\<exists>!u. \<exists>e. step_aux g e u v)"
end

context Destruct1nPath
begin
lemma in_epath_evalid:
  assumes SV: "StepValid pg" and P: "valid_epath g u p v" and E: "e \<in> set p"
  shows "evalid g e"
proof -
  interpret SV: StepValid pg by fact
  show ?thesis using P E
  proof (induction p arbitrary: u)
    case Nil then show ?case by simp
  next
    case (Cons a p)
    obtain w where A: "step_aux g a u w" and W: "valid_epath g w p v"
      using valid_epath_cons_inv[OF Cons.prems(1)] by blast
    show ?case using Cons.prems(2) SV.step_evalid[OF A] Cons.IH[OF W] by auto
  qed
qed

context
  fixes gvalid :: "'g \<Rightarrow> bool" and listV :: "'g \<Rightarrow> 'v list" and g :: 'g
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid" and SG: "SimpleGraph pg gvalid"
    and G: "gvalid g" and FG: "FiniteGraph pg listV gvalid"
begin
interpretation FE: FiniteEGraph pg "FiniteGraph_Operations.listE_from_finite_graph pg listV" gvalid
  by (rule finite_graph_finite_egraph[OF SV NE SG FG])
interpretation EL: EListBijective pg gvalid FE.cleaned_listE
  by (rule elist_bijective[OF SV NE FG SG])

lemma simple_epath_length_bounded:
  assumes P: "is_simple_epath g u p v"
  shows "Zlength p \<le> EL.edge_num g"
proof -
  have W: "valid_epath g u p v" and D: "distinct p" using P unfolding is_simple_epath_def by auto
  have SUB: "set p \<subseteq> set (FE.cleaned_listE g)"
    using in_epath_evalid[OF SV W] EL.bijective_edges[OF G] by auto
  have L: "length p \<le> length (FE.cleaned_listE g)"
    using card_mono[OF finite_set SUB]
    by (simp add: distinct_card[OF D] distinct_card[OF EL.bijective_listE_NoDup[OF G]])
  show ?thesis using L by (simp add: Zlength_def EL.edge_num_def)
qed

theorem longest_simple_epath_exists:
  assumes V: "\<exists>v. vvalid g v"
  shows "\<exists>p. max_object_of_subset (\<le>) (\<lambda>p. \<exists>u v. is_simple_epath g u p v) Zlength p"
proof -
  obtain v0 where V0: "vvalid g v0" using V by blast
  let ?A = "{n::nat. \<exists>u v p. is_simple_epath g u p v \<and> length p = n}"
  have P0: "is_simple_epath g v0 [] v0" by (simp add: is_simple_epath_def valid_epath_empty)
  have ZERO: "0 \<in> ?A" using P0 by auto
  have BOUND: "?A \<subseteq> {..length (FE.cleaned_listE g)}"
  proof
    fix n assume "n \<in> ?A"
    then obtain u v p where P: "is_simple_epath g u p v" and N: "length p = n" by blast
    show "n \<in> {..length (FE.cleaned_listE g)}"
      using simple_epath_length_bounded[OF P] N by (simp add: Zlength_def EL.edge_num_def)
  qed
  have FIN: "finite ?A" by (rule finite_subset[OF BOUND]) simp
  have NON: "?A \<noteq> {}" using ZERO by blast
  have "Max ?A \<in> ?A" by (rule Max_in[OF FIN NON])
  then obtain u v p where P: "is_simple_epath g u p v" and LEN: "length p = Max ?A" by blast
  have MAX: "max_object_of_subset (\<le>) (\<lambda>p. \<exists>u v. is_simple_epath g u p v) Zlength p"
    unfolding MaxMin.max_object_of_subset_def
  proof (intro conjI allI impI)
    show "\<exists>u v. is_simple_epath g u p v" using P by blast
  next
    fix q assume "\<exists>u v. is_simple_epath g u q v"
    then have Q: "length q \<in> ?A" by blast
    have "length q \<le> Max ?A" by (rule Max_ge[OF FIN Q])
    then show "Zlength q \<le> Zlength p" using LEN by (simp add: Zlength_def)
  qed
  show ?thesis using MAX by blast
qed

context
  fixes tree :: "'g \<Rightarrow> bool"
  assumes TR: "Tree pg pd tree" and SU: "StepUniqueUndirected pg gvalid"
    and UG: "UndirectedGraph pg" and TG: "tree g"
begin
interpretation T: Tree pg pd tree by fact
interpretation SU: StepUniqueUndirected pg gvalid by fact
interpretation UG: UndirectedGraph pg by fact
interpretation NE: NoEmptyEdge pg gvalid by fact
interpretation SV: StepValid pg by fact

theorem at_least_one_leaf:
  assumes E: "\<exists>e. evalid g e"
  shows "\<exists>v. is_leaf g v"
proof -
  obtain a where EA: "evalid g a" using E by blast
  obtain x0 y0 where S0: "step_aux g a x0 y0" using NE.no_empty_edge[OF G EA] by blast
  have VV: "\<exists>v. vvalid g v" using SV.step_vvalid1[OF S0] by blast
  obtain p where MAX: "max_object_of_subset (\<le>) (\<lambda>p. \<exists>u v. is_simple_epath g u p v) Zlength p"
    using longest_simple_epath_exists[OF VV] by blast
  obtain r v where P: "is_simple_epath g r p v" using MAX unfolding MaxMin.max_object_of_subset_def by blast
  have MAXP: "\<And>q. (\<exists>u v. is_simple_epath g u q v) \<Longrightarrow> Zlength q \<le> Zlength p"
    using MAX unfolding MaxMin.max_object_of_subset_def by blast
  have N: "p \<noteq> []"
  proof
    assume NIL: "p = []"
    have "is_simple_epath g x0 [a] y0" using valid_epath_single[OF S0] by (simp add: is_simple_epath_def)
    then have "Zlength [a] \<le> Zlength p" using MAXP by blast
    then show False by (simp add: NIL Zlength_def)
  qed
  have EQ0: "p = butlast p @ [last p]" by (rule sym, rule append_butlast_last_id[OF N])
  obtain q e where EQ: "p = q @ [e]" using EQ0 by blast
  have VP: "valid_epath g r (q @ [e]) v" and DP: "distinct p" using P EQ unfolding is_simple_epath_def by auto
  obtain w where Q: "valid_epath g r q w" and S: "step_aux g e w v"
    using valid_epath_snoc_inv[OF VP] by blast
  have LEAF: "is_leaf g v"
    unfolding is_leaf_def
  proof (rule ex1I[where a=w])
    show "\<exists>e. step_aux g e w v" using S by blast
  next
    fix x assume "\<exists>e. step_aux g e x v"
    then obtain f where F: "step_aux g f x v" by blast
    show "x = w"
    proof (cases "f = e")
      case True
      then show ?thesis using SU.step_aux_unique_undirected[OF G S] F by blast
    next
      case False
      have NF: "f \<notin> set p"
      proof
        assume IN: "f \<in> set p"
        obtain q' where EQ': "p = q' @ [f]"
          using isabelle_incident_last[OF TR SU UG G TG P IN F] by blast
        have "last p = e" using EQ by simp
        moreover have "last p = f" using EQ' by simp
        ultimately show False using False by blast
      qed
      have REV: "step_aux g f v x" by (rule UG.step_sym[OF F])
      have VLONG: "valid_epath g r (p @ [f]) x"
        by (rule valid_epath_snoc[OF _ REV]) (use P in \<open>simp add: is_simple_epath_def\<close>)
      have SLONG: "is_simple_epath g r (p @ [f]) x" using VLONG DP NF by (simp add: is_simple_epath_def)
      have "Zlength (p @ [f]) \<le> Zlength p" using MAXP SLONG by blast
      then show ?thesis by (simp add: Zlength_def)
    qed
  qed
  show ?thesis using LEAF by blast
qed
end
end
end

context Path_Operations
begin
definition parent_edge_rel :: "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> bool" where
  "parent_edge_rel g r x e \<longleftrightarrow>
    (\<exists>p w. is_simple_epath g r (p @ [e]) x \<and> step_aux g e w x)"
end

context Destruct1nPath
begin
context
  fixes tree :: "'g \<Rightarrow> bool" and gvalid :: "'g \<Rightarrow> bool" and g :: 'g
  assumes TR: "Tree pg pd tree" and SU: "StepUniqueUndirected pg gvalid"
    and UG: "UndirectedGraph pg" and G: "gvalid g" and TG: "tree g"
begin

lemma path_to_endpoint_uses_incident_edge_last:
  "is_simple_epath g r p x \<Longrightarrow> e \<in> set p \<Longrightarrow> step_aux g e y x \<Longrightarrow> \<exists>p'. p = p' @ [e]"
  by (rule isabelle_incident_last[OF TR SU UG G TG])

lemma edge_of_vertex_exists:
  assumes R: "vvalid g r" and X: "vvalid g x" and N: "x \<noteq> r"
  shows "\<exists>e. parent_edge_rel g r x e"
proof -
  obtain q where Q: "is_simple_epath g r q x" using tree_unique_simple_epath[OF TR SU UG G TG R X] by blast
  have V: "valid_epath g r q x" using Q unfolding is_simple_epath_def by blast
  have NQ: "q \<noteq> []" using V N valid_epath_nil_inv by blast
  have EQ: "q = butlast q @ [last q]" by (rule sym, rule append_butlast_last_id[OF NQ])
  have W: "valid_epath g r (butlast q @ [last q]) x" using V EQ by simp
  obtain w where S: "step_aux g (last q) w x" using valid_epath_snoc_inv[OF W] by blast
  have QS: "is_simple_epath g r (butlast q @ [last q]) x" by (subst EQ[symmetric]) (rule Q)
  have "parent_edge_rel g r x (last q)" unfolding parent_edge_rel_def
    by (intro exI[where x="butlast q"] exI[where x=w] conjI) (rule QS, rule S)
  then show ?thesis by blast
qed

lemma parent_edge_rel_right_unique:
  assumes A: "parent_edge_rel g r x e1" and B: "parent_edge_rel g r x e2"
  shows "e1 = e2"
proof -
  obtain p1 where P1: "is_simple_epath g r (p1 @ [e1]) x" using A unfolding parent_edge_rel_def by blast
  obtain p2 where P2: "is_simple_epath g r (p2 @ [e2]) x" using B unfolding parent_edge_rel_def by blast
  have EQ: "p1 @ [e1] = p2 @ [e2]" by (rule tree_one_simple_epath[OF TR SU UG G TG P1 P2])
  show ?thesis using arg_cong[OF EQ, of last] by simp
qed
end

lemma parent_edge_prefix_simple:
  assumes SU: "StepUniqueUndirected pg gvalid" and G: "gvalid g"
    and P: "is_simple_epath g r (p @ [e]) y" and S: "step_aux g e x y"
  shows "is_simple_epath g r p x"
proof -
  interpret SU: StepUniqueUndirected pg gvalid by fact
  have V: "valid_epath g r (p @ [e]) y" and D: "distinct (p @ [e])" using P unfolding is_simple_epath_def by auto
  obtain z where W: "valid_epath g r p z" and E: "step_aux g e z y"
    using valid_epath_snoc_inv[OF V] by blast
  have ZX: "z = x" using SU.step_aux_unique_undirected[OF G E S] by blast
  show ?thesis using W D ZX by (simp add: is_simple_epath_def)
qed

context
  fixes tree :: "'g \<Rightarrow> bool" and gvalid :: "'g \<Rightarrow> bool" and g :: 'g
  assumes TR: "Tree pg pd tree" and SU: "StepUniqueUndirected pg gvalid"
    and UG: "UndirectedGraph pg" and G: "gvalid g" and TG: "tree g"
begin
interpretation SU: StepUniqueUndirected pg gvalid by fact

lemma parent_edge_rel_left_unique:
  assumes A: "parent_edge_rel g r x e" and B: "parent_edge_rel g r y e"
  shows "x = y"
proof -
  obtain px wx where PX: "is_simple_epath g r (px @ [e]) x" and EX: "step_aux g e wx x"
    using A unfolding parent_edge_rel_def by blast
  obtain py wy where PY: "is_simple_epath g r (py @ [e]) y" and EY: "step_aux g e wy y"
    using B unfolding parent_edge_rel_def by blast
  show ?thesis
  proof (cases "x = y")
    case True then show ?thesis .
  next
    case False
    then have WY: "wy = x" using SU.step_aux_unique_undirected[OF G EX EY] by blast
    have PYS: "is_simple_epath g r py x"
      by (rule parent_edge_prefix_simple[OF SU G PY]) (use EY WY in simp)
    have EQ: "px @ [e] = py" by (rule tree_one_simple_epath[OF TR SU UG G TG PX PYS])
    have "distinct ((px @ [e]) @ [e])" using PY EQ unfolding is_simple_epath_def by blast
    then show ?thesis by (simp add: distinct_append)
  qed
qed

lemma parent_edge_rel_of_vertex_in_list:
  assumes F: "list_all2 (parent_edge_rel g r) xs es" and X: "x \<in> set xs" and P: "parent_edge_rel g r x e"
  shows "e \<in> set es"
proof -
  have U: "\<And>x a b. parent_edge_rel g r x a \<Longrightarrow> parent_edge_rel g r x b \<Longrightarrow> a = b"
    by (rule parent_edge_rel_right_unique[OF TR SU UG G TG])
  show ?thesis using F X P by (induction arbitrary: x e rule: list_all2_induct) (auto dest: U)
qed
end
end

context Path_Operations
begin
lemma parent_edge_rel_of_edge_in_list:
  "list_all2 (parent_edge_rel g r) xs es \<Longrightarrow> e \<in> set es \<Longrightarrow>
    \<exists>x. x \<in> set xs \<and> parent_edge_rel g r x e"
  by (induction arbitrary: e rule: list_all2_induct) auto
end

context Destruct1nPath
begin
context
  fixes tree :: "'g \<Rightarrow> bool" and gvalid :: "'g \<Rightarrow> bool" and g :: 'g
  assumes TR: "Tree pg pd tree" and SU: "StepUniqueUndirected pg gvalid"
    and UG: "UndirectedGraph pg" and G: "gvalid g" and TG: "tree g"
begin
interpretation T: Tree pg pd tree by fact
interpretation UG: UndirectedGraph pg by fact

context
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid"
begin
interpretation SV: StepValid pg by fact
interpretation NE: NoEmptyEdge pg gvalid by fact

lemma edge_has_parent_vertex:
  assumes R: "vvalid g r" and E: "evalid g e"
  shows "\<exists>x. x \<noteq> r \<and> vvalid g x \<and> parent_edge_rel g r x e"
proof -
  obtain u v where S: "step_aux g e u v" using NE.no_empty_edge[OF G E] by blast
  have U: "vvalid g u" and V: "vvalid g v" using SV.step_vvalid1[OF S] SV.step_vvalid2[OF S] by auto
  obtain pu where PU: "is_simple_epath g r pu u" using tree_unique_simple_epath[OF TR SU UG G TG R U] by blast
  obtain pv where PV: "is_simple_epath g r pv v" using tree_unique_simple_epath[OF TR SU UG G TG R V] by blast
  have END: "\<And>x p y. vvalid g x \<Longrightarrow> is_simple_epath g r p x \<Longrightarrow> e \<in> set p \<Longrightarrow>
    step_aux g e y x \<Longrightarrow> \<exists>x. x \<noteq> r \<and> vvalid g x \<and> parent_edge_rel g r x e"
  proof -
    fix x p y assume VX: "vvalid g x" and P: "is_simple_epath g r p x"
      and IN: "e \<in> set p" and S: "step_aux g e y x"
    obtain q where EQ: "p = q @ [e]" using path_to_endpoint_uses_incident_edge_last[OF TR SU UG G TG P IN S] by blast
    have NP: "p \<noteq> []" using IN by auto
    have N: "x \<noteq> r"
    proof
      assume XR: "x = r"
      have LOOP: "is_simple_epath g r p r" using P XR by simp
      show False using T.tree_no_curcuit[OF TG] LOOP NP by blast
    qed
    have PS: "is_simple_epath g r (q @ [e]) x" using P EQ by simp
    have PR: "parent_edge_rel g r x e" unfolding parent_edge_rel_def using PS S by blast
    show "\<exists>x. x \<noteq> r \<and> vvalid g x \<and> parent_edge_rel g r x e" using N VX PR by blast
  qed
  show ?thesis
  proof (cases "e \<in> set pu")
    case True show ?thesis by (rule END[OF U PU True UG.step_sym[OF S]])
  next
    case NU: False
    show ?thesis
    proof (cases "e \<in> set pv")
      case True show ?thesis by (rule END[OF V PV True S])
    next
      case NV: False
      have WU: "valid_epath g r pu u" and WV: "valid_epath g r pv v"
        using PU PV unfolding is_simple_epath_def by auto
      have REV: "valid_epath g u (rev pu) r" by (rule valid_epath_rev[OF UG WU])
      have W: "valid_epath g u (rev pu @ pv) v" by (rule valid_epath_app[OF REV WV])
      have N: "e \<notin> set (rev pu @ pv)" using NU NV by simp
      have "reachable_without g e u v" by (rule valid_epath_reachable_without[OF W N])
      then show ?thesis using tree_edge_is_bridge[OF TR SU UG G TG S] by blast
    qed
  qed
qed
end

lemma parent_edges_for_vertices:
  assumes R: "vvalid g r" and D: "distinct (r # xs)" and V: "\<forall>x\<in>set xs. vvalid g x"
  shows "\<exists>es. list_all2 (parent_edge_rel g r) xs es \<and> distinct es \<and> Zlength es = Zlength xs"
  using D V
proof (induction xs)
  case Nil then show ?case by (intro exI[where x="[]"]) (simp add: Zlength_def)
next
  case (Cons x xs)
  have X: "vvalid g x" and NR: "x \<noteq> r" and DT: "distinct (r # xs)" and VT: "\<forall>y\<in>set xs. vvalid g y"
    using Cons.prems by auto
  obtain e where E: "parent_edge_rel g r x e" using edge_of_vertex_exists[OF TR SU UG G TG R X NR] by blast
  obtain es where F: "list_all2 (parent_edge_rel g r) xs es" and DE: "distinct es" and L: "Zlength es = Zlength xs"
    using Cons.IH[OF DT VT] by blast
  have N: "e \<notin> set es"
  proof
    assume "e \<in> set es"
    then obtain y where Y: "y \<in> set xs" and EY: "parent_edge_rel g r y e"
      using parent_edge_rel_of_edge_in_list[OF F] by blast
    have "x = y" by (rule parent_edge_rel_left_unique[OF TR SU UG G TG E EY])
    then show False using Y Cons.prems by auto
  qed
  show ?case by (intro exI[where x="e # es"])
    (use E F DE N L in \<open>auto simp: Zlength_def\<close>)
qed

context
  fixes listV :: "'g \<Rightarrow> 'v list"
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid" and SG: "SimpleGraph pg gvalid"
    and FG: "FiniteGraph pg listV gvalid"
begin
interpretation FG: FiniteGraph pg listV gvalid by fact
interpretation VL: VListBijective pg gvalid FG.cleaned_listV by (rule FG.vlist_bijective)
interpretation FE: FiniteEGraph pg "FiniteGraph_Operations.listE_from_finite_graph pg listV" gvalid
  by (rule finite_graph_finite_egraph[OF SV NE SG FG])
interpretation EL: EListBijective pg gvalid FE.cleaned_listE by (rule elist_bijective[OF SV NE FG SG])
interpretation SV: StepValid pg by fact

theorem tree_size_formula0:
  assumes POS: "VL.vertex_num g > 0"
  shows "VL.vertex_num g - 1 = EL.edge_num g"
proof -
  have N: "FG.cleaned_listV g \<noteq> []" using POS by (auto simp: VL.vertex_num_def Zlength_def)
  obtain r vs where EQ: "FG.cleaned_listV g = r # vs" using N by (cases "FG.cleaned_listV g") auto
  have R: "vvalid g r" and V: "\<forall>x\<in>set vs. vvalid g x"
    using VL.bijective_vertices[OF G] EQ by auto
  have D: "distinct (r # vs)" using VL.bijective_listV_NoDup[OF G] EQ by simp
  obtain es where F: "list_all2 (parent_edge_rel g r) vs es" and DE: "distinct es" and L: "Zlength es = Zlength vs"
    using parent_edges_for_vertices[OF R D V] by blast
  have SET: "set es = set (FE.cleaned_listE g)"
  proof (rule set_eqI)
    fix e
    show "e \<in> set es \<longleftrightarrow> e \<in> set (FE.cleaned_listE g)"
    proof
      assume "e \<in> set es"
      then obtain x where P: "parent_edge_rel g r x e" using parent_edge_rel_of_edge_in_list[OF F] by blast
      then obtain p w where S: "step_aux g e w x" unfolding parent_edge_rel_def by blast
      show "e \<in> set (FE.cleaned_listE g)" using SV.step_evalid[OF S] EL.bijective_edges[OF G] by blast
    next
      assume "e \<in> set (FE.cleaned_listE g)"
      then have E: "evalid g e" using EL.bijective_edges[OF G] by blast
      obtain x where X: "x \<noteq> r" "vvalid g x" and P: "parent_edge_rel g r x e"
        using edge_has_parent_vertex[OF SV NE R E] by blast
      have IN: "x \<in> set vs" using X VL.bijective_vertices[OF G] EQ by auto
      show "e \<in> set es" by (rule parent_edge_rel_of_vertex_in_list[OF TR SU UG G TG F IN P])
    qed
  qed
  have LEN: "length es = length (FE.cleaned_listE g)"
    using arg_cong[OF SET, of card] by (simp add: distinct_card[OF DE] distinct_card[OF EL.bijective_listE_NoDup[OF G]])
  show ?thesis using L LEN EQ by (simp add: VL.vertex_num_def EL.edge_num_def Zlength_def)
qed
end
end
end

locale TotalWeight_Operations = EListBijective_Operations bijective_listE + EdgeWeight weight
  for bijective_listE :: "'g \<Rightarrow> 'e list" and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option"
begin
definition total_weight :: "'g \<Rightarrow> 'g \<Rightarrow> int option" where
  "total_weight r g = foldr Z_op_plus (map (weight r) (bijective_listE g)) (Some 0)"
end

locale GraphValidity_Operations = Graph pg + GValid gvalid
  for pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool"

locale MST_Operations = GraphValidity_Operations pg gvalid + TotalWeight_Operations bijective_listE weight
  for pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool"
    and bijective_listE :: "'g \<Rightarrow> 'e list" and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option" +
  fixes tree :: "'g \<Rightarrow> bool"
begin
definition is_mst :: "'g \<Rightarrow> 'g \<Rightarrow> bool" where
  "is_mst r g \<longleftrightarrow> min_object_of_subset Z_op_le
    (\<lambda>g. gvalid g \<and> tree g \<and> subgraph_vertex_eq pg pg g r) (total_weight r) g"

lemma is_mst_legal:
  "is_mst r y \<Longrightarrow> gvalid y \<and> tree y \<and> subgraph_vertex_eq pg pg y r"
  unfolding is_mst_def MaxMin.min_object_of_subset_def by blast

lemma mst_edge_step:
  assumes NE: "NoEmptyEdge pg gvalid" and SU: "StepUniqueUndirected pg gvalid" and UG: "UndirectedGraph pg"
    and R: "gvalid r" and M: "is_mst r y" and E: "evalid y e" and S: "step_aux r e u v"
  shows "step_aux y e u v"
proof -
  interpret NE: NoEmptyEdge pg gvalid by fact
  interpret SU: StepUniqueUndirected pg gvalid by fact
  interpret UG: UndirectedGraph pg by fact
  have Y: "gvalid y" and SUB: "subgraph_vertex_eq pg pg y r" using is_mst_legal[OF M] by auto
  interpret SUB: subgraph_vertex_eq pg pg y r by fact
  obtain a b where AB: "step_aux y e a b" using NE.no_empty_edge[OF Y E] by blast
  have SR: "step_aux r e a b" by (rule SUB.subgraph_step_aux[OF AB])
  show ?thesis using SU.step_aux_unique_undirected[OF R S SR] AB UG.step_sym by blast
qed
end

context Destruct1nPath
begin
context
  fixes tree :: "'g \<Rightarrow> bool" and gvalid :: "'g \<Rightarrow> bool" and g :: 'g and listV :: "'g \<Rightarrow> 'v list"
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid" and SU: "StepUniqueUndirected pg gvalid"
    and UG: "UndirectedGraph pg" and SG: "SimpleGraph pg gvalid" and AL: "addLeafExist pg gvalid"
    and TR: "Tree pg pd tree" and G: "gvalid g" and TG: "tree g" and FG: "FiniteGraph pg listV gvalid"
begin
interpretation FG: FiniteGraph pg listV gvalid by fact
interpretation VL: VListBijective pg gvalid FG.cleaned_listV by (rule FG.vlist_bijective)
interpretation FE: FiniteEGraph pg "FiniteGraph_Operations.listE_from_finite_graph pg listV" gvalid
  by (rule finite_graph_finite_egraph[OF SV NE SG FG])
interpretation EL: EListBijective pg gvalid FE.cleaned_listE by (rule elist_bijective[OF SV NE FG SG])

theorem tree_size_formula:
  "VL.vertex_num g > 0 \<Longrightarrow> VL.vertex_num g - 1 = EL.edge_num g"
  by (rule tree_size_formula0[OF TR SU UG G TG SV NE SG FG])
end
end

context GraphValidity_Operations
begin
definition connected_subgraph_eq :: "'g \<Rightarrow> 'g \<Rightarrow> bool" where
  "connected_subgraph_eq g h \<longleftrightarrow> gvalid h \<and> connected h \<and> subgraph_vertex_eq pg pg h g"

lemma connected_subgraph_eq_refl:
  assumes G: "gvalid g" and C: "connected g"
  shows "connected_subgraph_eq g g"
proof -
  have S: "subgraph_vertex_eq pg pg g g" by unfold_locales simp_all
  show ?thesis using G C S unfolding connected_subgraph_eq_def by blast
qed

context
  fixes bijective_listE :: "'g \<Rightarrow> 'e list"
begin
interpretation E: EListBijective_Operations bijective_listE .

lemma connected_subgraph_eq_edge_num_lt_bounded:
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid" and EL: "EListBijective pg gvalid bijective_listE"
    and G: "gvalid g" and H: "connected_subgraph_eq g h"
  shows "E.edge_num h \<le> E.edge_num g"
proof -
  interpret SV: StepValid pg by fact
  interpret NE: NoEmptyEdge pg gvalid by fact
  interpret EL: EListBijective pg gvalid bijective_listE by fact
  have HV: "gvalid h" and S: "subgraph_vertex_eq pg pg h g" using H unfolding connected_subgraph_eq_def by auto
  interpret S: subgraph_vertex_eq pg pg h g by fact
  have SUB: "set (bijective_listE h) \<subseteq> set (bijective_listE g)"
  proof
    fix e assume "e \<in> set (bijective_listE h)"
    then have EV: "evalid h e" using EL.bijective_edges[OF HV] by blast
    obtain x y where XY: "step_aux h e x y" using NE.no_empty_edge[OF HV EV] by blast
    have "evalid g e" by (rule SV.step_evalid[OF S.subgraph_step_aux[OF XY]])
    then show "e \<in> set (bijective_listE g)" using EL.bijective_edges[OF G] by blast
  qed
  have L: "length (bijective_listE h) \<le> length (bijective_listE g)"
    using card_mono[OF finite_set SUB]
    by (simp add: distinct_card[OF EL.bijective_listE_NoDup[OF HV]] distinct_card[OF EL.bijective_listE_NoDup[OF G]])
  show ?thesis using L by (simp add: E.edge_num_def Zlength_def)
qed

lemma connected_subgraph_eq_edge_num_gt_bounded:
  "connected_subgraph_eq g h \<Longrightarrow> E.edge_num h \<ge> 0"
  by (simp add: E.edge_num_def Zlength_def)

lemma connected_subgraph_eq_exist:
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid" and EL: "EListBijective pg gvalid bijective_listE"
    and G: "gvalid g" and C: "connected g"
  shows "\<exists>h. min_object_of_subset (\<le>) (connected_subgraph_eq g) E.edge_num h"
proof -
  let ?P = "\<lambda>n. \<exists>h. connected_subgraph_eq g h \<and> length (bijective_listE h) = n"
  have SELF: "connected_subgraph_eq g g" by (rule connected_subgraph_eq_refl[OF G C])
  have EX: "\<exists>n. ?P n" using SELF by blast
  have "?P (LEAST n. ?P n)" by (rule LeastI_ex[OF EX])
  then obtain h where H: "connected_subgraph_eq g h" and L: "length (bijective_listE h) = (LEAST n. ?P n)" by blast
  have MIN: "min_object_of_subset (\<le>) (connected_subgraph_eq g) E.edge_num h"
    unfolding MaxMin.min_object_of_subset_def
  proof (intro conjI allI impI)
    show "connected_subgraph_eq g h" by (rule H)
  next
    fix k assume K: "connected_subgraph_eq g k"
    have "?P (length (bijective_listE k))" using K by blast
    then have "(LEAST n. ?P n) \<le> length (bijective_listE k)" by (rule Least_le)
    then show "E.edge_num h \<le> E.edge_num k" using L by (simp add: E.edge_num_def Zlength_def)
  qed
  show ?thesis using MIN by blast
qed
end
end

context Destruct1nPath
begin
context
  fixes tree :: "'g \<Rightarrow> bool" and gvalid :: "'g \<Rightarrow> bool"
    and bijective_listE :: "'g \<Rightarrow> 'e list" and g :: 'g
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid" and SU: "StepUniqueUndirected pg gvalid"
    and UG: "UndirectedGraph pg" and EL: "EListBijective pg gvalid bijective_listE"
    and TR: "Tree pg pd tree" and G: "gvalid g" and C: "connected g" and AE: "addEdgeExist pg gvalid"
begin
interpretation V: GraphValidity_Operations pg gvalid .
interpretation EL: EListBijective pg gvalid bijective_listE by fact
interpretation SV: StepValid pg by fact
interpretation SU: StepUniqueUndirected pg gvalid by fact
interpretation UG: UndirectedGraph pg by fact
interpretation NE: NoEmptyEdge pg gvalid by fact
interpretation AE: addEdgeExist pg gvalid by fact
interpretation T: Tree pg pd tree by fact

lemma spanningtree_exist:
  "\<exists>h. gvalid h \<and> tree h \<and> subgraph_vertex_eq pg pg h g"
proof -
  obtain h where MIN: "min_object_of_subset (\<le>) (V.connected_subgraph_eq g) EL.edge_num h"
    using V.connected_subgraph_eq_exist[OF SV NE EL G C] by blast
  have H: "V.connected_subgraph_eq g h" and BOUND: "\<And>i. V.connected_subgraph_eq g i \<Longrightarrow> EL.edge_num h \<le> EL.edge_num i"
    using MIN unfolding MaxMin.min_object_of_subset_def by blast+
  have HV: "gvalid h" and HC: "connected h" and HS: "subgraph_vertex_eq pg pg h g"
    using H unfolding V.connected_subgraph_eq_def by auto
  interpret HS: subgraph_vertex_eq pg pg h g by fact
  have TH: "tree h"
  proof (rule T.tree_decide[OF HC], rule notI)
    assume "\<exists>z es. es \<noteq> [] \<and> is_simple_epath h z es z"
    then obtain z es where N: "es \<noteq> []" and P0: "is_simple_epath h z es z" by blast
    obtain e p where EQ: "es = e # p" using N by (cases es) auto
    have P: "valid_epath h z (e # p) z" and D: "distinct (e # p)" using P0 EQ unfolding is_simple_epath_def by auto
    obtain v where E: "step_aux h e z v" and REST: "valid_epath h v p z"
      using valid_epath_cons_inv[OF P] by blast
    obtain i where IV: "gvalid i" and ADD: "addEdge pg pg i h z v e"
      and IZ: "vvalid i z" and IV': "vvalid i v" and NI: "\<not> evalid i e"
      using AE.addEdge_valid_inv[OF HV SV.step_vvalid1[OF E] SV.step_vvalid2[OF E] SV.step_evalid[OF E] E] by blast
    interpret ADD: addEdge pg pg i h z v e by fact
    have NP: "e \<notin> set p" using D by simp
    have RESTI: "valid_epath i v p z" by (rule addEdge2_valid_epath_new_to_old[OF ADD REST NP])
    have REVI: "valid_epath i z (rev p) v" by (rule valid_epath_rev[OF UG RESTI])
    have RZV: "reachable i z v" by (rule valid_epath_reachable[OF REVI])
    have RVZ: "reachable i v z" by (rule valid_epath_reachable[OF RESTI])
    have EDGE: "\<And>f x y. step_aux h f x y \<Longrightarrow> reachable i x y"
    proof -
      fix f x y assume F: "step_aux h f x y"
      show "reachable i x y"
      proof (cases "f = e")
        case True
        have F': "step_aux h e x y" using F True by simp
        show ?thesis using SU.step_aux_unique_undirected[OF HV F' E] RZV RVZ by blast
      next
        case False
        have "step_aux i f x y" by (rule addEdge2_keep_step[OF ADD F False])
        then show ?thesis by (rule step_trivial[THEN step_rt])
      qed
    qed
    have STEP: "\<And>x y. step h x y \<Longrightarrow> reachable i x y" using EDGE unfolding step_def by blast
    have REACH: "\<And>x y. reachable h x y \<Longrightarrow> reachable i x y"
    proof -
      fix x y assume R: "reachable h x y"
      show "reachable i x y" using R unfolding reachable_def
      proof (induction rule: rtranclp_induct)
        case base then show ?case by simp
      next
        case (step a b)
        have AB: "rtranclp (step i) a b" using STEP[OF step.hyps(2)] unfolding reachable_def .
        show ?case by (rule rtranclp_trans[OF step.IH AB])
      qed
    qed
    have CI: "connected i" unfolding connected_def
    proof (intro allI impI)
      fix x y assume X: "vvalid i x" and Y: "vvalid i y"
      have XH: "vvalid h x" and YH: "vvalid h y" using X Y ADD.addEdge_vvalid by blast+
      have "reachable h x y" using HC XH YH unfolding connected_def by blast
      then show "reachable i x y" by (rule REACH)
    qed
    have VI: "\<And>x. vvalid i x \<longleftrightarrow> vvalid h x" using ADD.addEdge_vvalid IZ IV' by blast
    have SI: "subgraph_vertex_eq pg pg i g"
      by unfold_locales (use VI HS.subgraph_vertex HS.subgraph_step_aux ADD.addEdge_step_aux in \<open>blast+\<close>)
    have IC: "V.connected_subgraph_eq g i" using IV CI SI unfolding V.connected_subgraph_eq_def by blast
    have PERM: "mset (bijective_listE h) = mset (e # bijective_listE i)"
      by (rule Graph.addEdge_elist_permutation[OF ADD NI EL.bijective_listE_NoDup[OF IV] _ EL.bijective_listE_NoDup[OF HV]])
        (use EL.bijective_edges[OF IV] EL.bijective_edges[OF HV] in auto)
    have LEN: "length (bijective_listE h) = Suc (length (bijective_listE i))"
      using mset_eq_length[OF PERM] by simp
    show False using BOUND[OF IC] LEN by (simp add: EL.edge_num_def Zlength_def)
  qed
  show ?thesis using HV TH HS by blast
qed

context
  fixes weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option"
begin
interpretation W: TotalWeight_Operations bijective_listE weight .
interpretation M: MST_Operations pg gvalid bijective_listE weight tree .

theorem connected_have_mst: "\<exists>h. M.is_mst g h"
proof -
  let ?sum = "\<lambda>xs. foldr Z_op_plus (map (weight g) xs) (Some 0)"
  let ?legal = "\<lambda>h. gvalid h \<and> tree h \<and> subgraph_vertex_eq pg pg h g"
  have COMM: "\<And>x y z. Z_op_plus (weight g x) (Z_op_plus (weight g y) z) =
    Z_op_plus (weight g y) (Z_op_plus (weight g x) z)"
    by (case_tac "weight g x"; case_tac "weight g y"; case_tac z)
      (simp_all add: Z_op_plus_def algebra_simps)
  interpret F: comp_fun_commute "\<lambda>e. Z_op_plus (weight g e)"
    by unfold_locales (rule ext, simp only: comp_apply, rule COMM)
  have FOLD: "\<And>xs. ?sum xs = fold_mset (\<lambda>e. Z_op_plus (weight g e)) (Some 0) (mset xs)"
  proof -
    fix xs
    show "?sum xs = fold_mset (\<lambda>e. Z_op_plus (weight g e)) (Some 0) (mset xs)"
      by (induction xs) (simp_all add: F.fold_mset_add_mset)
  qed
  have PERM: "\<And>xs ys. mset xs = mset ys \<Longrightarrow> ?sum xs = ?sum ys"
    by (simp add: FOLD)
  obtain xss where COMPLETE: "\<forall>ys. distinct ys \<longrightarrow> set ys \<subseteq> set (bijective_listE g) \<longrightarrow>
    (\<exists>xs\<in>set xss. mset xs = mset ys)"
    using Nodup_all_sublists[OF EL.bijective_listE_NoDup[OF G]] by blast
  let ?represented = "\<lambda>xs. xs \<in> set xss \<and> (\<exists>h. ?legal h \<and> mset xs = mset (bijective_listE h))"
  have EDGES: "\<And>h. ?legal h \<Longrightarrow> set (bijective_listE h) \<subseteq> set (bijective_listE g)"
  proof -
    fix h assume H: "?legal h"
    have HV: "gvalid h" and SUB: "subgraph_vertex_eq pg pg h g" using H by auto
    interpret S: subgraph_vertex_eq pg pg h g by fact
    show "set (bijective_listE h) \<subseteq> set (bijective_listE g)"
    proof
      fix e assume "e \<in> set (bijective_listE h)"
      then have EV: "evalid h e" using EL.bijective_edges[OF HV] by blast
      obtain x y where E: "step_aux h e x y" using NE.no_empty_edge[OF HV EV] by blast
      have "evalid g e" by (rule SV.step_evalid[OF S.subgraph_step_aux[OF E]])
      then show "e \<in> set (bijective_listE g)" using EL.bijective_edges[OF G] by blast
    qed
  qed
  obtain h0 where H0: "?legal h0" using spanningtree_exist by blast
  have D0: "distinct (bijective_listE h0)" by (rule EL.bijective_listE_NoDup) (use H0 in blast)
  obtain l0 where IN0: "l0 \<in> set xss" and P0: "mset l0 = mset (bijective_listE h0)"
    using COMPLETE D0 EDGES[OF H0] by blast
  have R0: "?represented l0" using IN0 P0 H0 by blast
  have FINMIN: "\<exists>lm. min_object_of_subset Z_op_le ?represented ?sum lm"
    by (rule Z_op_finite_min[where P="?represented" and f="?sum" and xs=xss and x=l0, OF IN0 R0]) blast
  obtain lm where MIN: "min_object_of_subset Z_op_le ?represented ?sum lm" using FINMIN by blast
  have REPR: "?represented lm" and BOUND: "\<And>l. ?represented l \<Longrightarrow> Z_op_le (?sum lm) (?sum l)"
    using MIN unfolding MaxMin.min_object_of_subset_def by blast+
  obtain hm where HM: "?legal hm" and PM: "mset lm = mset (bijective_listE hm)" using REPR by blast
  have MST: "M.is_mst g hm"
    unfolding M.is_mst_def MaxMin.min_object_of_subset_def
  proof (rule conjI)
    show "?legal hm" by (rule HM)
  next
    show "\<forall>h. ?legal h \<longrightarrow> Z_op_le (W.total_weight g hm) (W.total_weight g h)"
    proof (intro allI impI)
      fix h assume H: "?legal h"
      have DH: "distinct (bijective_listE h)" by (rule EL.bijective_listE_NoDup) (use H in blast)
      obtain lh where INH: "lh \<in> set xss" and PH: "mset lh = mset (bijective_listE h)"
        using COMPLETE DH EDGES[OF H] by blast
      have RH: "?represented lh" using INH PH H by blast
      show "Z_op_le (W.total_weight g hm) (W.total_weight g h)"
        using BOUND[OF RH] PERM[OF PM] PERM[OF PH] by (simp only: W.total_weight_def)
    qed
  qed
  show ?thesis using MST by blast
qed
end

end
end

end
