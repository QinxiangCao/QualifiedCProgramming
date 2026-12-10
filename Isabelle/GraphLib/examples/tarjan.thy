theory tarjan
  imports "GraphLib.dfstree" "GraphLib.subgraph" "GraphLib.undirected_basic"
begin

record ('v, 'e) OriginalGraphType =
  original_vvalid :: "'v \<Rightarrow> bool"
  original_step :: "'e \<Rightarrow> bool"
  original_step_fst :: "'e \<Rightarrow> 'v"
  original_step_snd :: "'e \<Rightarrow> 'v"
  original_listV :: "'v list"

locale OriginalGraphProp =
  fixes origin :: "('v, 'e) OriginalGraphType"
  assumes original_step_fst_valid: "original_step origin e \<Longrightarrow> original_vvalid origin (original_step_fst origin e)"
    and original_step_snd_valid: "original_step origin e \<Longrightarrow> original_vvalid origin (original_step_snd origin e)"
    and original_finite_vertices: "original_vvalid origin v \<Longrightarrow> v \<in> set (original_listV origin)"

definition original_step_aux where
  "original_step_aux g e x y \<longleftrightarrow> original_vvalid g x \<and> original_vvalid g y \<and>
    original_step g e \<and> ((original_step_fst g e = x \<and> original_step_snd g e = y) \<or>
      (original_step_fst g e = y \<and> original_step_snd g e = x))"

lemma original_vx: "original_step_aux g e x y \<Longrightarrow> original_vvalid g x"
  by (simp add: original_step_aux_def)
lemma original_vy: "original_step_aux g e x y \<Longrightarrow> original_vvalid g y"
  by (simp add: original_step_aux_def)
lemma original_ve: "original_step_aux g e x y \<Longrightarrow> original_step g e"
  by (simp add: original_step_aux_def)
lemma original_vH: "original_step_aux g e x y \<Longrightarrow>
  (original_step_fst g e = x \<and> original_step_snd g e = y) \<or>
  (original_step_fst g e = y \<and> original_step_snd g e = x)"
  by (simp add: original_step_aux_def)

definition OriginalGraph_graph :: "(('v, 'e) OriginalGraphType, 'v, 'e) graph_data" where
  "OriginalGraph_graph = \<lparr>vvalid = original_vvalid, evalid = original_step, step_aux = original_step_aux\<rparr>"

definition OriginalGraph_gvalid where "OriginalGraph_gvalid = OriginalGraphProp"

lemma OriginalGraph_stepvalid: "StepValid (OriginalGraph_graph :: (('v, 'e) OriginalGraphType, 'v, 'e) graph_data)"
  by unfold_locales (auto simp: OriginalGraph_graph_def original_step_aux_def)

lemma OriginalGraph_noemptyedge: "NoEmptyEdge (OriginalGraph_graph :: (('v, 'e) OriginalGraphType, 'v, 'e) graph_data) OriginalGraph_gvalid"
proof
  fix g e assume G: "OriginalGraph_gvalid g" and E: "evalid OriginalGraph_graph g e"
  interpret G: OriginalGraphProp g using G unfolding OriginalGraph_gvalid_def .
  show "\<exists>x y. step_aux OriginalGraph_graph g e x y"
    using E G.original_step_fst_valid G.original_step_snd_valid
    unfolding OriginalGraph_graph_def original_step_aux_def by auto
qed

lemma OriginalGraph_stepuniqueundirected: "StepUniqueUndirected (OriginalGraph_graph :: (('v, 'e) OriginalGraphType, 'v, 'e) graph_data) OriginalGraph_gvalid"
  by unfold_locales (auto simp: OriginalGraph_graph_def original_step_aux_def)

lemma OriginalGraph_undirected: "UndirectedGraph (OriginalGraph_graph :: (('v, 'e) OriginalGraphType, 'v, 'e) graph_data)"
  by unfold_locales (auto simp: OriginalGraph_graph_def original_step_aux_def)

lemma Original_finitegraph: "FiniteGraph (OriginalGraph_graph :: (('v, 'e) OriginalGraphType, 'v, 'e) graph_data) original_listV OriginalGraph_gvalid"
proof
  fix g v assume G: "OriginalGraph_gvalid g" and V: "vvalid OriginalGraph_graph g v"
  interpret G: OriginalGraphProp g using G unfolding OriginalGraph_gvalid_def .
  show "v \<in> set (original_listV g)" using G.original_finite_vertices V
    by (simp add: OriginalGraph_graph_def)
qed

record ('v, 'e) RootedTreeType =
  vset :: "'v \<Rightarrow> bool"
  theroot :: 'v
  parent :: "'v \<Rightarrow> 'v"
  edge :: "'v \<Rightarrow> 'e option"
  listV :: "'v list"

bundle tarjan_tree_syntax
begin
  notation vset ("_.'(vset')" [1000] 1000)
    and theroot ("_.'(root')" [1000] 1000)
    and parent ("_.'(parent')" [1000] 1000)
    and edge ("_.'(edge')" [1000] 1000)
end

locale RootedTreeProp =
  fixes rt :: "('v, 'e) RootedTreeType"
  assumes root_no_edge: "edge rt (theroot rt) = None"
    and edge_some: "vset rt v \<Longrightarrow> v \<noteq> theroot rt \<Longrightarrow> \<exists>e. edge rt v = Some e"
    and edge_unique: "vset rt v1 \<Longrightarrow> vset rt v2 \<Longrightarrow> edge rt v1 = edge rt v2 \<Longrightarrow> v1 = v2"
    and root_valid: "vset rt (theroot rt)"
    and parent_valid: "vset rt v \<Longrightarrow> vset rt (parent rt v)"
    and path_exist: "vset rt v \<Longrightarrow> rtranclp (\<lambda>x y. parent rt y = x) (theroot rt) v"
    and finite_vertices: "vset rt v \<Longrightarrow> v \<in> set (listV rt)"

definition rt_vvalid where "rt_vvalid g v \<longleftrightarrow> vset g v"
definition rt_evalid where "rt_evalid g e \<longleftrightarrow> (\<exists>v. vset g v \<and> edge g v = Some e)"
definition rt_step_aux where
  "rt_step_aux g e x y \<longleftrightarrow> vset g x \<and> vset g y \<and> edge g y = Some e \<and> parent g y = x"

lemma vx: "rt_step_aux g e x y \<Longrightarrow> vset g x" by (simp add: rt_step_aux_def)
lemma vy: "rt_step_aux g e x y \<Longrightarrow> vset g y" by (simp add: rt_step_aux_def)
lemma ve: "rt_step_aux g e x y \<Longrightarrow> edge g y = Some e" by (simp add: rt_step_aux_def)
lemma vp: "rt_step_aux g e x y \<Longrightarrow> parent g y = x" by (simp add: rt_step_aux_def)

definition Rootedtree_graph :: "(('v, 'e) RootedTreeType, 'v, 'e) graph_data" where
  "Rootedtree_graph = \<lparr>vvalid = rt_vvalid, evalid = rt_evalid, step_aux = rt_step_aux\<rparr>"
definition Rootedtree_gvalid where "Rootedtree_gvalid = RootedTreeProp"

lemma Rootedtree_stepvalid: "StepValid (Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data)"
  by unfold_locales (auto simp: Rootedtree_graph_def rt_step_aux_def rt_vvalid_def rt_evalid_def)

lemma Rootedtree_noemptyedge: "NoEmptyEdge (Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data) Rootedtree_gvalid"
proof
  fix g e assume G: "Rootedtree_gvalid g" and E: "evalid Rootedtree_graph g e"
  interpret G: RootedTreeProp g using G unfolding Rootedtree_gvalid_def .
  show "\<exists>x y. step_aux Rootedtree_graph g e x y"
    using E G.parent_valid unfolding Rootedtree_graph_def rt_step_aux_def rt_evalid_def by auto
qed

lemma Rootedtree_directedgragh: "StepUniqueDirected (Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data) Rootedtree_gvalid"
proof
  fix g e x1 y1 x2 y2
  assume G: "Rootedtree_gvalid g" and A: "step_aux Rootedtree_graph g e x1 y1"
    and B: "step_aux Rootedtree_graph g e x2 y2"
  interpret G: RootedTreeProp g using G unfolding Rootedtree_gvalid_def .
  have "y1 = y2" using A B G.edge_unique
    unfolding Rootedtree_graph_def rt_step_aux_def by auto
  then show "x1 = x2 \<and> y1 = y2" using A B
    unfolding Rootedtree_graph_def rt_step_aux_def by auto
qed

lemma RootedTree_finitegraph: "FiniteGraph (Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data) listV Rootedtree_gvalid"
proof
  fix g v assume G: "Rootedtree_gvalid g" and V: "vvalid Rootedtree_graph g v"
  interpret G: RootedTreeProp g using G unfolding Rootedtree_gvalid_def .
  show "v \<in> set (listV g)" using V G.finite_vertices
    by (simp add: Rootedtree_graph_def rt_vvalid_def)
qed

context RootedTreeProp
begin
lemma isabelle_root_reachable:
  assumes V: "vset rt v"
  shows "Graph.reachable Rootedtree_graph rt (theroot rt) v"
proof -
  have "\<And>v. rtranclp (\<lambda>x y. parent rt y = x) (theroot rt) v \<Longrightarrow>
    vset rt v \<Longrightarrow> Graph.reachable Rootedtree_graph rt (theroot rt) v"
  proof -
    fix v assume R: "rtranclp (\<lambda>x y. parent rt y = x) (theroot rt) v"
    show "vset rt v \<Longrightarrow> Graph.reachable Rootedtree_graph rt (theroot rt) v"
      using R
    proof (induction rule: rtranclp_induct)
      case base then show ?case by (simp add: Graph.reachable_def)
    next
      case (step a b)
      show ?case
      proof (cases "b = theroot rt")
        case True then show ?thesis by (simp add: Graph.reachable_def)
      next
        case False
        have A: "vset rt a" using parent_valid[OF step.prems] step.hyps(2) by simp
        obtain e where E: "edge rt b = Some e" using edge_some[OF step.prems False] by blast
        have S: "Graph.step Rootedtree_graph rt a b"
          using A step.prems E step.hyps(2)
          by (auto simp: Graph.step_def Rootedtree_graph_def rt_step_aux_def)
        show ?thesis using step.IH[OF A] S unfolding Graph.reachable_def
          by (rule rtranclp.rtrancl_into_rtrancl)
      qed
    qed
  qed
  then show ?thesis using path_exist[OF V] V by blast
qed

lemma isabelle_no_back_from_root:
  assumes R: "Graph.reachable Rootedtree_graph rt (theroot rt) x"
  shows "\<And>y. Graph.reachable Rootedtree_graph rt x y \<Longrightarrow> \<not> Graph.step Rootedtree_graph rt y x"
proof -
  let ?S = "Graph.step Rootedtree_graph rt"
  have U: "\<And>a b c. ?S a c \<Longrightarrow> ?S b c \<Longrightarrow> a = b"
    by (auto simp: Graph.step_def Rootedtree_graph_def rt_step_aux_def)
  have N: "\<And>a. \<not> ?S a (theroot rt)"
    using root_no_edge by (auto simp: Graph.step_def Rootedtree_graph_def rt_step_aux_def)
  have "\<And>y. rtranclp ?S x y \<Longrightarrow> \<not> ?S y x"
    using R unfolding Graph.reachable_def
  proof (induction rule: rtranclp_induct)
    case base then show ?case using N by blast
  next
    case (step a b)
    show ?case
    proof
      assume B: "?S y b"
      have Y: "y = a" by (rule U[OF B step.hyps(2)])
      have BA: "rtranclp ?S b a" using step.prems Y by simp
      then show False
      proof (cases rule: rtranclp.cases)
        case rtrancl_refl
        then show False using step.IH[of a] step.hyps(2) by auto
      next
        case (rtrancl_into_rtrancl c)
        have AB: "rtranclp ?S a b" by (rule r_into_rtranclp) (rule step.hyps(2))
        have "rtranclp ?S a c"
          by (rule rtranclp_trans[OF AB rtrancl_into_rtrancl(1)])
        then show False using step.IH rtrancl_into_rtrancl(2) by blast
      qed
    qed
  qed
  then show "\<And>y. Graph.reachable Rootedtree_graph rt x y \<Longrightarrow> \<not> Graph.step Rootedtree_graph rt y x"
    unfolding Graph.reachable_def .
qed
end

lemma Rootedtree_forest: "Forest (Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data) Rootedtree_gvalid"
proof -
  interpret SV: StepValid "Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data"
    by (rule Rootedtree_stepvalid)
  interpret UD: StepUniqueDirected "Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data" Rootedtree_gvalid
    by (rule Rootedtree_directedgragh)
  show ?thesis
  proof unfold_locales
    fix g e1 x1 y e2 x2
    assume "Rootedtree_gvalid g" "step_aux Rootedtree_graph g e1 x1 y" "step_aux Rootedtree_graph g e2 x2 y"
    then show "e1 = e2" by (auto simp: Rootedtree_graph_def rt_step_aux_def)
  next
    fix g x y
    assume G: "Rootedtree_gvalid g" and R: "Graph.reachable Rootedtree_graph g x y"
    interpret G: RootedTreeProp g using G unfolding Rootedtree_gvalid_def .
    show "\<not> Graph.step Rootedtree_graph g y x"
    proof
      assume S: "Graph.step Rootedtree_graph g y x"
      have V: "vset g x" using S by (auto simp: Graph.step_def Rootedtree_graph_def rt_step_aux_def)
      show False using G.isabelle_no_back_from_root[OF G.isabelle_root_reachable[OF V] R] S by blast
    qed
  qed
qed

lemma Rootedtree_prop: "RootedTree (Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data) Rootedtree_gvalid theroot"
proof -
  interpret F: Forest "Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data" Rootedtree_gvalid
    by (rule Rootedtree_forest)
  show ?thesis
  proof unfold_locales
    fix g assume G: "Rootedtree_gvalid g"
    interpret G: RootedTreeProp g using G unfolding Rootedtree_gvalid_def .
    show "vvalid Rootedtree_graph g (theroot g)" using G.root_valid
      by (simp add: Rootedtree_graph_def rt_vvalid_def)
  next
    fix g x assume G: "Rootedtree_gvalid g" and X: "vvalid Rootedtree_graph g x"
    interpret G: RootedTreeProp g using G unfolding Rootedtree_gvalid_def .
    show "Graph.reachable Rootedtree_graph g (theroot g) x"
      using G.isabelle_root_reachable X by (simp add: Rootedtree_graph_def rt_vvalid_def)
  qed
qed

lemma simple_graph: "SimpleGraph (Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data) Rootedtree_gvalid"
proof -
  interpret F: Forest "Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data" Rootedtree_gvalid
    by (rule Rootedtree_forest)
  show ?thesis
  proof unfold_locales
    fix g e1 x y e2
    assume "Rootedtree_gvalid g" "step_aux Rootedtree_graph g e1 x y" "step_aux Rootedtree_graph g e2 x y"
    then show "e1 = e2" by (auto simp: Rootedtree_graph_def rt_step_aux_def)
  next
    fix g e x assume G: "Rootedtree_gvalid g"
    show "\<not> step_aux Rootedtree_graph g e x x"
    proof
      assume E: "step_aux Rootedtree_graph g e x x"
      have S: "Graph.step Rootedtree_graph g x x" by (rule Graph.step_trivial[OF E])
      show False using Forest.no_reachable_back_edge[OF Rootedtree_forest G, of x x] S
        by (simp add: Graph.reachable_def)
    qed
  qed
qed

locale Tarjan_Operations =
  fixes g :: "('v, 'e) OriginalGraphType" and dfstree :: "('v, 'e) RootedTreeType"
    and dfn :: "'v \<Rightarrow> nat"
begin
interpretation A: Graph "OriginalGraph_graph :: (('v, 'e) OriginalGraphType, 'v, 'e) graph_data" .
interpretation B: Graph "Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data" .

definition no_cross_edge where
  "no_cross_edge \<longleftrightarrow> (\<forall>x y. A.reachable g (theroot dfstree) x \<longrightarrow>
    A.reachable g (theroot dfstree) y \<longrightarrow> A.step g x y \<longrightarrow>
    B.reachable dfstree x y \<or> B.reachable dfstree y x)"

definition reachable_visited where
  "reachable_visited \<longleftrightarrow> (\<forall>u. A.reachable g (theroot dfstree) u \<longrightarrow> B.vvalid dfstree u)"

definition step_without_tree where
  "step_without_tree x y \<longleftrightarrow> (\<exists>e. A.step_aux g e x y \<and> \<not> B.evalid dfstree e)"
definition subtree_step where
  "subtree_step y w \<longleftrightarrow> (\<exists>z. B.offspring dfstree y z \<and> step_without_tree z w)"
definition low_tree where
  "low_tree y = Sets.lift_union (\<or>) (B.offspring dfstree y) (subtree_step y)"
definition is_low_v where
  "is_low_v v lowv \<longleftrightarrow> min_value_of_subset (\<le>) (low_tree v) dfn lowv"
definition is_low where
  "is_low fun_low \<longleftrightarrow> (\<forall>v. B.vvalid dfstree v \<longrightarrow> is_low_v v (fun_low v))"
definition low_valid_v where
  "low_valid_v v fun_low \<longleftrightarrow> min_value_of_subset (\<le>)
    (Sets.lift_union (\<or>) (min_value_of_subset (\<le>) (B.step dfstree v) fun_low)
      (min_value_of_subset (\<le>) (Sets.lift_union (\<or>) (step_without_tree v) (\<lambda>x. v = x)) dfn))
    id (fun_low v)"
definition low_valid where
  "low_valid fun_low \<longleftrightarrow> (\<forall>v. B.vvalid dfstree v \<longrightarrow> low_valid_v v fun_low)"

lemma low_valid1:
  assumes L: "is_low low" and Y: "B.vvalid dfstree y" and Z: "B.offspring dfstree y z"
  shows "low y \<le> dfn z"
proof -
  have M: "min_value_of_subset (\<le>) (low_tree y) dfn (low y)"
    using L Y unfolding is_low_def is_low_v_def by blast
  have Z': "low_tree y z" using Z unfolding low_tree_def Sets.lift_union_def by simp
  show ?thesis using M Z' unfolding min_value_of_subset_def min_object_of_subset_def by auto
qed

lemma low_valid2:
  assumes L: "is_low low" and Y: "B.vvalid dfstree y" and Z: "B.offspring dfstree y z"
    and W: "step_without_tree z w"
  shows "low y \<le> dfn w"
proof -
  have M: "min_value_of_subset (\<le>) (low_tree y) dfn (low y)"
    using L Y unfolding is_low_def is_low_v_def by blast
  have W': "low_tree y w" using Z W unfolding low_tree_def subtree_step_def Sets.lift_union_def by blast
  show ?thesis using M W' unfolding min_value_of_subset_def min_object_of_subset_def by auto
qed

lemma low_intros:
  assumes L: "is_low low" and Y: "B.vvalid dfstree y"
  shows "
    (\<exists>z. B.offspring dfstree y z \<and> low y = dfn z) \<or>
    (\<exists>z w. B.offspring dfstree y z \<and> step_without_tree z w \<and> low y = dfn w)"
proof -
  have M: "is_low_v y (low y)" using L Y unfolding is_low_def by blast
  obtain w where W: "low_tree y w" "dfn w = low y"
    using M unfolding is_low_v_def min_value_of_subset_def min_object_of_subset_def by blast
  have LW: "low y = dfn w" using W(2) by simp
  show ?thesis using W(1) LW unfolding low_tree_def subtree_step_def Sets.lift_union_def by blast
qed

lemma low_witness: "is_low_v w n \<Longrightarrow> \<exists>x. low_tree w x \<and> dfn x = n"
  unfolding is_low_v_def min_value_of_subset_def min_object_of_subset_def by blast
lemma low_bound: "is_low_v w n \<Longrightarrow> low_tree w x \<Longrightarrow> n \<le> dfn x"
  unfolding is_low_v_def min_value_of_subset_def min_object_of_subset_def by blast

context
  assumes TV: "Rootedtree_gvalid dfstree"
begin
interpretation T: RootedTree "Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data"
  Rootedtree_gvalid theroot by (rule Rootedtree_prop)

lemma subtree_decompose:
  "Sets.lift_equiv (=) (B.offspring dfstree u)
    (Sets.lift_union (\<or>) (\<lambda>x. u = x) (\<lambda>w. \<exists>z. B.step dfstree u z \<and> B.offspring dfstree z w))"
  unfolding Sets.lift_equiv_def Sets.lift_union_def
  using T.real_offspring[OF TV] B.step_reachable_reachable
  by (auto simp: B.offspring_def B.reachable_def)

lemma subtree_step_decompose:
  assumes V: "B.vvalid dfstree y"
  shows "Sets.lift_equiv (=) (subtree_step y)
    (Sets.lift_union (\<or>) (step_without_tree y) (\<lambda>w. \<exists>z. B.step dfstree y z \<and> subtree_step z w))"
  using subtree_decompose[of y] B.step_reachable_reachable
  unfolding Sets.lift_equiv_def Sets.lift_union_def subtree_step_def
  by (auto simp: B.offspring_def B.reachable_def; blast)

theorem low_tree_decompose:
  assumes V: "B.vvalid dfstree y"
  shows "Sets.lift_equiv (=) (low_tree y)
    (Sets.lift_union (\<or>) (Sets.lift_union (\<or>) (\<lambda>x. y = x) (step_without_tree y))
      (\<lambda>w. \<exists>z. B.step dfstree y z \<and> low_tree z w))"
  using subtree_decompose[of y] subtree_step_decompose[OF V]
  unfolding low_tree_def Sets.lift_equiv_def Sets.lift_union_def by blast
end

lemma low_valid_induction:
  assumes IH: "\<And>w. B.step dfstree v w \<Longrightarrow> is_low_v w (fun_low w)"
  shows "Sets.lift_equiv (=) (min_value_of_subset (\<le>) (B.step dfstree v) fun_low)
    (min_value_of_subset (\<le>) (\<lambda>w. \<exists>z. B.step dfstree v z \<and> low_tree z w) dfn)"
proof -
  have W: "\<And>z. B.step dfstree v z \<Longrightarrow> \<exists>w. low_tree z w \<and> dfn w = fun_low z"
    by (rule low_witness[OF IH])
  have L: "\<And>z w. B.step dfstree v z \<Longrightarrow> low_tree z w \<Longrightarrow> fun_low z \<le> dfn w"
    by (rule low_bound[OF IH])
  let ?P = "B.step dfstree v"
  let ?Q = "\<lambda>w. \<exists>z. ?P z \<and> low_tree z w"
  have F: "\<forall>z. ?P z \<longrightarrow> (\<exists>w. ?Q w \<and> dfn w \<le> fun_low z)"
  proof (intro allI impI)
    fix z assume Z: "?P z"
    obtain w where W': "low_tree z w" "dfn w = fun_low z" using W[OF Z] by blast
    show "\<exists>w. ?Q w \<and> dfn w \<le> fun_low z" using Z W' by (intro exI[where x=w]) auto
  qed
  have R: "\<forall>w. ?Q w \<longrightarrow> (\<exists>z. ?P z \<and> fun_low z \<le> dfn w)"
    using L by blast
  have TO: "TotalOrder ((\<le>) :: nat \<Rightarrow> nat \<Rightarrow> bool)" by unfold_locales auto
  show ?thesis unfolding Sets.lift_equiv_def
  proof (intro allI iffI)
    fix n assume M: "min_value_of_subset (\<le>) ?P fun_low n"
    show "min_value_of_subset (\<le>) ?Q dfn n" by (rule min_eq_forward[OF TO M F R])
  next
    fix n assume M: "min_value_of_subset (\<le>) ?Q dfn n"
    show "min_value_of_subset (\<le>) ?P fun_low n" by (rule min_eq_forward[OF TO M R F])
  qed
qed

lemma low_valid_induction_is_low:
  assumes TV: "Rootedtree_gvalid dfstree" and V: "B.vvalid dfstree v"
    and IH: "\<And>w. B.step dfstree v w \<Longrightarrow> is_low_v w (fun_low w)"
    and L: "low_valid_v v fun_low"
  shows "is_low_v v (fun_low v)"
proof -
  have E: "\<And>n. min_value_of_subset (\<le>) (B.step dfstree v) fun_low n \<longleftrightarrow>
    min_value_of_subset (\<le>) (\<lambda>w. \<exists>z. B.step dfstree v z \<and> low_tree z w) dfn n"
    using low_valid_induction[OF IH] unfolding Sets.lift_equiv_def by blast
  have D: "\<And>w. low_tree v w \<longleftrightarrow> (v = w \<or> step_without_tree v w) \<or>
    (\<exists>z. B.step dfstree v z \<and> low_tree z w)"
    using low_tree_decompose[OF TV V] unfolding Sets.lift_equiv_def Sets.lift_union_def by blast
  let ?P = "\<lambda>w. \<exists>z. B.step dfstree v z \<and> low_tree z w"
  let ?Q = "Sets.lift_union (\<or>) (step_without_tree v) (\<lambda>x. v = x)"
  have CM: "min_value_of_subset (\<le>) (B.step dfstree v) fun_low = min_value_of_subset (\<le>) ?P dfn"
    by (rule ext) (use E in blast)
  have M: "min_value_of_subset (\<le>)
    (Sets.lift_union (\<or>) (min_value_of_subset (\<le>) ?P dfn) (min_value_of_subset (\<le>) ?Q dfn)) id (fun_low v)"
    using L unfolding low_valid_v_def CM .
  have U: "Sets.lift_equiv (=) (min_value_of_subset (\<le>) (Sets.lift_union (\<or>) ?P ?Q) dfn)
    (min_value_of_subset (\<le>)
      (Sets.lift_union (\<or>) (min_value_of_subset (\<le>) ?P dfn) (min_value_of_subset (\<le>) ?Q dfn)) id)"
    by (rule min_union_iff)
  have EQ: "low_tree v = Sets.lift_union (\<or>) ?P ?Q"
    by (rule ext) (use D in \<open>auto simp: Sets.lift_union_def\<close>)
  show ?thesis using U M unfolding is_low_v_def EQ Sets.lift_equiv_def by blast
qed

lemma low_valid_implies_is_low:
  assumes TV: "Rootedtree_gvalid dfstree" and FG: "FiniteGraph
    (Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data) enum Rootedtree_gvalid"
    and L: "low_valid fun_low"
  shows "is_low fun_low"
proof -
  interpret T: RootedTree "Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data"
    Rootedtree_gvalid theroot by (rule Rootedtree_prop)
  have "\<And>v. B.vvalid dfstree v \<longrightarrow> is_low_v v (fun_low v)"
  proof -
    fix v
    show "B.vvalid dfstree v \<longrightarrow> is_low_v v (fun_low v)"
    proof (rule T.rooted_tree_induction_bottom_up[OF TV FG])
      fix v assume IH: "\<And>u. B.step dfstree v u \<Longrightarrow> B.vvalid dfstree u \<longrightarrow> is_low_v u (fun_low u)"
      show "B.vvalid dfstree v \<longrightarrow> is_low_v v (fun_low v)"
      proof
        assume VV: "B.vvalid dfstree v"
        have C: "\<And>u. B.step dfstree v u \<Longrightarrow> is_low_v u (fun_low u)"
          using IH T.step_vvalid by blast
        have LV: "low_valid_v v fun_low" using L VV unfolding low_valid_def by blast
        show "is_low_v v (fun_low v)" by (rule low_valid_induction_is_low[OF TV VV C LV])
      qed
    qed
  qed
  then show ?thesis unfolding is_low_def by blast
qed

context
  assumes G: "OriginalGraph_gvalid g" and TV: "Rootedtree_gvalid dfstree"
    and SUB: "Graph_Pair.subgraph Rootedtree_graph OriginalGraph_graph dfstree g"
    and D: "B.dfn_valid dfstree dfn"
begin
interpretation T: RootedTree "Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data"
  Rootedtree_gvalid theroot by (rule Rootedtree_prop)
interpretation OS: StepValid "OriginalGraph_graph :: (('v, 'e) OriginalGraphType, 'v, 'e) graph_data"
  by (rule OriginalGraph_stepvalid)
interpretation OU: UndirectedGraph "OriginalGraph_graph :: (('v, 'e) OriginalGraphType, 'v, 'e) graph_data"
  by (rule OriginalGraph_undirected)
interpretation ON: StepUniqueUndirected "OriginalGraph_graph :: (('v, 'e) OriginalGraphType, 'v, 'e) graph_data" OriginalGraph_gvalid
  by (rule OriginalGraph_stepuniqueundirected)
interpretation TN: NoEmptyEdge "Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data" Rootedtree_gvalid
  by (rule Rootedtree_noemptyedge)
interpretation S: Graph_Pair "Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data"
  "OriginalGraph_graph :: (('v, 'e) OriginalGraphType, 'v, 'e) graph_data" .

private lemma isabelle_sub_step:
  "B.step_aux dfstree e x y \<Longrightarrow> A.step_aux g e x y"
  using SUB unfolding S.subgraph_def by blast

private lemma isabelle_sub_reachable:
  "B.reachable dfstree x y \<Longrightarrow> A.reachable g x y"
  by (rule S.sub_reachable[OF SUB])
    (rule Rootedtree_stepvalid, rule OriginalGraph_stepvalid, rule TV, assumption)

private lemma isabelle_sub_without:
  "B.reachable_without dfstree e x y \<Longrightarrow> A.reachable_without g e x y"
  by (rule S.sub_reachable_without[OF SUB Rootedtree_stepvalid OriginalGraph_stepvalid])

private lemma isabelle_original_root_reachable:
  "B.vvalid dfstree v \<Longrightarrow> A.reachable g (theroot dfstree) v"
  by (rule isabelle_sub_reachable) (rule T.root_is_root[OF TV])

context
  assumes NC: "no_cross_edge" and LOW: "is_low low"
begin

lemma closed_offspring:
  assumes LT: "dfn x < low y" and E: "B.step_aux dfstree e x y"
    and R: "A.reachable_without g e y z"
  shows "B.offspring dfstree y z"
  using R unfolding A.reachable_without_def
proof (induction rule: rtranclp_induct)
  case base then show ?case by (simp add: B.offspring_def B.reachable_def)
next
  case (step z w)
  obtain f where F: "A.step_aux g f z w" and NE: "e \<noteq> f"
    using step.hyps(2) unfolding A.step_without_def by blast
  have VY: "B.vvalid dfstree y" by (rule T.step_vvalid2[OF E])
  have RZ: "A.reachable g (theroot dfstree) z"
    by (rule A.reachable_trans[OF isabelle_original_root_reachable[OF VY]
      isabelle_sub_reachable[OF step.IH[unfolded B.offspring_def]]])
  have RW: "A.reachable g (theroot dfstree) w"
    by (rule A.reachable_step_reachable[OF RZ A.step_trivial[OF F]])
  have C: "B.offspring dfstree z w \<or> B.offspring dfstree w z"
    using NC RZ RW A.step_trivial[OF F] unfolding no_cross_edge_def B.offspring_def by blast
  then show ?case
  proof
    assume ZW: "B.offspring dfstree z w"
    show ?thesis using B.reachable_trans step.IH ZW unfolding B.offspring_def by blast
  next
    assume WZ: "B.offspring dfstree w z"
    have C': "B.offspring dfstree y w \<or> B.offspring dfstree w y"
      by (rule T.offspring_one_reachable[OF TV WZ step.IH])
    show ?thesis
    proof (cases "B.offspring dfstree y w")
      case True then show ?thesis .
    next
      case False
      have WY: "B.offspring dfstree w y" using C' False by blast
      have N: "w \<noteq> y" using False by (auto simp: B.offspring_def B.reachable_def)
      have WX: "B.offspring dfstree w x"
        by (rule T.one_reachable_down_up[OF TV WY B.step_trivial[OF E] N])
      show ?thesis
      proof (cases "B.evalid dfstree f")
        case True
        obtain a b where AB: "B.step_aux dfstree f a b"
          using TN.no_empty_edge[OF TV True] by blast
        have C'': "(a = z \<and> b = w) \<or> (a = w \<and> z = b)"
          by (rule ON.step_aux_unique_undirected[OF G isabelle_sub_step[OF AB] F])
        then show ?thesis
        proof
          assume "a = z \<and> b = w"
          then show ?thesis using AB step.IH B.reachable_step_reachable
            unfolding B.offspring_def B.step_def by blast
        next
          assume Q: "a = w \<and> z = b"
          have WZ': "B.step dfstree w z" using AB Q unfolding B.step_def by blast
          have P: "z = y \<and> x = w"
            by (rule T.step_subtree_pair[OF TV WZ' step.IH B.step_trivial[OF E] WX])
          have "e = f" using T.father_eunique[OF TV E] AB Q P by blast
          then show ?thesis using NE by blast
        qed
      next
        case False
        have LY: "low y \<le> dfn w" by (rule low_valid2[OF LOW VY step.IH])
          (use F False in \<open>auto simp: step_without_tree_def\<close>)
        have WX': "dfn w \<le> dfn x" by (rule B.dfn_valid_offspring[OF D WX])
        show ?thesis using LY WX' LT by arith
      qed
    qed
  qed
qed

lemma father_unreachable:
  assumes LT: "dfn x < low y" and E: "B.step_aux dfstree e x y"
  shows "\<not> A.reachable_without g e y x"
proof
  assume R: "A.reachable_without g e y x"
  have YX: "B.offspring dfstree y x"
    by (rule closed_offspring) (rule LT, rule E, rule R)
  show False using T.no_reachable_back_edge[OF TV YX[unfolded B.offspring_def]]
    B.step_trivial[OF E] by blast
qed

lemma tarjan:
  assumes E: "B.step_aux dfstree e x y"
  shows "A.is_bridge g e \<longleftrightarrow> dfn x < low y"
proof
  assume BR: "A.is_bridge g e"
  show "dfn x < low y"
  proof (rule ccontr)
    assume N: "\<not> dfn x < low y"
    have LE: "low y \<le> dfn x" using N by arith
    have VY: "B.vvalid dfstree y" by (rule T.step_vvalid2[OF E])
    have XY: "B.step dfstree x y" by (rule B.step_trivial[OF E])
    have DX: "dfn x < dfn y" using D XY unfolding B.dfn_valid_def by blast
    have YZ: "\<And>z. B.offspring dfstree y z \<Longrightarrow> dfn y \<le> dfn z"
      by (rule B.dfn_valid_offspring[OF D])
    have CLOW: "(\<exists>z. B.offspring dfstree y z \<and> low y = dfn z) \<or>
      (\<exists>z w. B.offspring dfstree y z \<and> step_without_tree z w \<and> low y = dfn w)"
      by (rule low_intros) (rule LOW, rule VY)
    have INTERNAL: "\<not> (\<exists>z. B.offspring dfstree y z \<and> low y = dfn z)"
      using YZ DX LE by fastforce
    obtain z w where Z: "B.offspring dfstree y z" and W: "step_without_tree z w"
      and LW: "low y = dfn w" using CLOW INTERNAL by blast
    obtain f where F: "A.step_aux g f z w" and FT: "\<not> B.evalid dfstree f"
      using W unfolding step_without_tree_def by blast
    have RZ: "A.reachable g (theroot dfstree) z"
      by (rule A.reachable_trans[OF isabelle_original_root_reachable[OF VY]
        isabelle_sub_reachable[OF Z[unfolded B.offspring_def]]])
    have RW: "A.reachable g (theroot dfstree) w"
      by (rule A.reachable_step_reachable[OF RZ A.step_trivial[OF F]])
    have C: "B.offspring dfstree z w \<or> B.offspring dfstree w z"
      using NC RZ RW A.step_trivial[OF F] unfolding no_cross_edge_def B.offspring_def by blast
    have WZ: "B.offspring dfstree w z"
    proof (rule disjE[OF C])
      assume ZW: "B.offspring dfstree z w"
      have "dfn z \<le> dfn w" by (rule B.dfn_valid_offspring[OF D ZW])
      then show ?thesis using YZ[OF Z] DX LE LW by arith
    qed assumption
    have XZ: "B.offspring dfstree x z"
      using B.step_reachable_reachable[OF XY Z[unfolded B.offspring_def]] unfolding B.offspring_def .
    have C': "B.offspring dfstree w x \<or> B.offspring dfstree x w"
      by (rule T.offspring_one_reachable[OF TV XZ WZ])
    have WX: "B.offspring dfstree w x"
    proof (rule disjE[OF C'])
      assume XW: "B.offspring dfstree x w"
      have "x = w"
      proof (rule ccontr)
        assume NW: "x \<noteq> w"
        have "dfn x < dfn w" by (rule B.dfn_valid_offspring'[OF D NW XW])
        then show False using LE LW by arith
      qed
      then show ?thesis by (simp add: B.offspring_def B.reachable_def)
    qed assumption
    have YZ': "A.reachable_without g e y z"
      by (rule isabelle_sub_without[OF T.reachable_without_step_offspring1[OF TV E Z]])
    have WX': "A.reachable_without g e w x"
      by (rule isabelle_sub_without[OF T.reachable_without_step_offspring2[OF TV E WX]])
    have EF: "e \<noteq> f" using T.step_evalid[OF E] FT by auto
    have ZW': "A.reachable_without g e z w"
      by (rule A.step_without_rt) (use F EF in \<open>auto simp: A.step_without_def\<close>)
    have YX: "A.reachable_without g e y x"
      using YZ' ZW' WX' unfolding A.reachable_without_def by (blast intro: rtranclp_trans)
    have "A.reachable_without g e x y"
      by (rule OU.reachable_without_sym[OF OriginalGraph_stepuniqueundirected YX])
    then show False using BR isabelle_sub_step[OF E] unfolding A.is_bridge_def by blast
  qed
next
  assume LT: "dfn x < low y"
  show "A.is_bridge g e"
    unfolding A.is_bridge_def
  proof (intro allI impI)
    fix u v assume F: "A.step_aux g e u v"
    have C: "(x = u \<and> y = v) \<or> (x = v \<and> u = y)"
      by (rule ON.step_aux_unique_undirected[OF G isabelle_sub_step[OF E] F])
    have NR: "\<not> A.reachable_without g e y x" by (rule father_unreachable) (rule LT, rule E)
    show "\<not> A.reachable_without g e u v"
      using C NR OU.reachable_without_sym[OF OriginalGraph_stepuniqueundirected]
      by blast
  qed
qed
end

lemma tree_path_safe:
  assumes R: "B.reachable dfstree u v" and NE: "\<not> B.evalid dfstree e"
  shows "A.reachable_without g e u v"
  using R unfolding B.reachable_def
proof (induction rule: rtranclp_induct)
  case base then show ?case by (simp add: A.reachable_without_def)
next
  case (step a b)
  obtain f where F: "B.step_aux dfstree f a b" using step.hyps(2) unfolding B.step_def by blast
  have EF: "e \<noteq> f" using NE T.step_evalid[OF F] by auto
  have "A.step_without g e a b" using isabelle_sub_step[OF F] EF unfolding A.step_without_def by blast
  then show ?case using step.IH unfolding A.reachable_without_def
    by (blast intro: rtranclp.rtrancl_into_rtrancl)
qed
end
end

definition reachable_edge where
  "reachable_edge g u e \<longleftrightarrow> (\<exists>x y. step_aux OriginalGraph_graph g e x y \<and>
    Graph.reachable OriginalGraph_graph g u x)"

context Tarjan_Operations
begin
interpretation A: Graph "OriginalGraph_graph :: (('v, 'e) OriginalGraphType, 'v, 'e) graph_data" .
interpretation B: Graph "Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data" .
context
  assumes G: "OriginalGraph_gvalid g" and TV: "Rootedtree_gvalid dfstree"
    and SUB: "Graph_Pair.subgraph Rootedtree_graph OriginalGraph_graph dfstree g"
    and D: "B.dfn_valid dfstree dfn"
begin
lemma tarjan_trivial:
  assumes RE: "reachable_edge g (theroot dfstree) e" and RV: "reachable_visited"
    and NE: "\<not> B.evalid dfstree e"
  shows "\<not> A.is_bridge g e"
proof
  assume BR: "A.is_bridge g e"
  interpret T: RootedTree "Rootedtree_graph :: (('v, 'e) RootedTreeType, 'v, 'e) graph_data"
    Rootedtree_gvalid theroot by (rule Rootedtree_prop)
  interpret OU: UndirectedGraph "OriginalGraph_graph :: (('v, 'e) OriginalGraphType, 'v, 'e) graph_data"
    by (rule OriginalGraph_undirected)
  obtain x y where E: "A.step_aux g e x y" and RX: "A.reachable g (theroot dfstree) x"
    using RE unfolding reachable_edge_def by blast
  have RY: "A.reachable g (theroot dfstree) y" by (rule A.reachable_step_reachable[OF RX A.step_trivial[OF E]])
  have VX: "B.vvalid dfstree x" and VY: "B.vvalid dfstree y"
    using RV RX RY unfolding reachable_visited_def by blast+
  have TX: "A.reachable_without g e (theroot dfstree) x"
    by (rule tree_path_safe[OF G TV SUB D T.root_is_root[OF TV VX] NE])
  have TY: "A.reachable_without g e (theroot dfstree) y"
    by (rule tree_path_safe[OF G TV SUB D T.root_is_root[OF TV VY] NE])
  have XR: "A.reachable_without g e x (theroot dfstree)"
    by (rule OU.reachable_without_sym[OF OriginalGraph_stepuniqueundirected TX])
  have "A.reachable_without g e x y" using XR TY unfolding A.reachable_without_def
    by (rule rtranclp_trans)
  then show False using BR E unfolding A.is_bridge_def by blast
qed
end
end

end
