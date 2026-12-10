theory subgraph
  imports epath
begin

locale Graph_Pair = A: Graph pg1 + B: Graph pg2
  for pg1 :: "('g1, 'v, 'e) graph_data" and pg2 :: "('g2, 'v, 'e) graph_data"
begin
definition subgraph :: "'g1 \<Rightarrow> 'g2 \<Rightarrow> bool" where
  "subgraph g1 g2 \<longleftrightarrow> (\<forall>x y e. A.step_aux g1 e x y \<longrightarrow> B.step_aux g2 e x y)"
end

locale subgraph2 = Graph_Pair pg1 pg2
  for pg1 :: "('g1, 'v, 'e) graph_data" and pg2 :: "('g2, 'v, 'e) graph_data" +
  fixes g1 :: 'g1 and g2 :: 'g2
  assumes subgraph2_vertex: "A.vvalid g1 x \<Longrightarrow> B.vvalid g2 x"
    and subgraph2_step_aux: "A.step_aux g1 e x y \<Longrightarrow> B.step_aux g2 e x y"

locale subgraph_vertex_eq = Graph_Pair pg1 pg2
  for pg1 :: "('g1, 'v, 'e) graph_data" and pg2 :: "('g2, 'v, 'e) graph_data" +
  fixes g1 :: 'g1 and g2 :: 'g2
  assumes subgraph_vertex: "A.vvalid g1 x \<longleftrightarrow> B.vvalid g2 x"
    and subgraph_step_aux: "A.step_aux g1 e x y \<Longrightarrow> B.step_aux g2 e x y"

locale addEdge = Graph_Pair pg1 pg2
  for pg1 :: "('g1, 'v, 'e) graph_data" and pg2 :: "('g2, 'v, 'e) graph_data" +
  fixes g1 :: 'g1 and g2 :: 'g2 and u v :: 'v and e :: 'e
  assumes addEdge_vvalid: "B.vvalid g2 x \<longleftrightarrow> A.vvalid g1 x \<or> x = u \<or> x = v"
    and addEdge_evalid: "B.evalid g2 a \<longleftrightarrow> A.evalid g1 a \<or> a = e"
    and addEdge_step_aux: "B.step_aux g2 a x y \<longleftrightarrow>
      A.step_aux g1 a x y \<or> (a = e \<and> ((x = u \<and> y = v) \<or> (x = v \<and> y = u)))"

locale addLeafExist = Graph pg + GValid gvalid
  for pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool" +
  assumes addLeaf_valid: "gvalid g \<Longrightarrow> step_aux g e u v \<Longrightarrow>
    (\<And>w. (\<exists>a. step_aux g a w v) \<Longrightarrow> u = w) \<Longrightarrow>
    \<exists>h. gvalid h \<and> (vvalid h u \<and> \<not> vvalid h v \<and> \<not> evalid h e) \<and> addEdge pg pg h g u v e"

locale addEdgeExist = Graph pg + GValid gvalid
  for pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool" +
  assumes addEdge_valid: "gvalid g \<Longrightarrow> vvalid g u \<Longrightarrow> vvalid g v \<Longrightarrow> \<not> evalid g e \<Longrightarrow>
    \<exists>h. gvalid h \<and> addEdge pg pg g h u v e"
    and addEdge_valid_inv: "gvalid g \<Longrightarrow> vvalid g u \<Longrightarrow> vvalid g v \<Longrightarrow> evalid g e \<Longrightarrow>
    step_aux g e u v \<Longrightarrow> \<exists>h. gvalid h \<and> addEdge pg pg h g u v e \<and> vvalid h u \<and> vvalid h v \<and> \<not> evalid h e"

locale addEdgeInSubgraph = Graph pg + GValid gvalid
  for pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool" +
  assumes add_original_edge_in_subgraph:
    "gvalid g \<Longrightarrow> gvalid s \<Longrightarrow> subgraph2 pg pg s g \<Longrightarrow> step_aux g e u v \<Longrightarrow>
      vvalid s u \<Longrightarrow> vvalid s v \<Longrightarrow> \<not> evalid s e \<Longrightarrow>
      \<exists>s'. gvalid s' \<and> addEdge pg pg s s' u v e \<and> subgraph2 pg pg s' g"
    and add_cut_edge_in_subgraph:
    "gvalid g \<Longrightarrow> gvalid s \<Longrightarrow> subgraph2 pg pg s g \<Longrightarrow> step_aux g e u v \<Longrightarrow>
      vvalid s u \<Longrightarrow> \<not> vvalid s v \<Longrightarrow> \<not> evalid s e \<Longrightarrow>
      \<exists>s'. gvalid s' \<and> addEdge pg pg s s' u v e \<and> subgraph2 pg pg s' g"
    and remove_edge_in_subgraph:
    "gvalid g \<Longrightarrow> gvalid h \<Longrightarrow> subgraph2 pg pg h g \<Longrightarrow> vvalid h u \<Longrightarrow> vvalid h v \<Longrightarrow>
      evalid h e \<Longrightarrow> step_aux h e u v \<Longrightarrow> \<exists>s. gvalid s \<and> addEdge pg pg s h u v e \<and>
        subgraph2 pg pg s g \<and> vvalid s u \<and> vvalid s v \<and> \<not> evalid s e"

locale addEdgeGValid = Graph pg + GValid gvalid
  for pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool" +
  assumes addEdge_gvalid: "gvalid g \<Longrightarrow> addEdge pg pg g h u v e \<Longrightarrow> gvalid h"

context Graph_Pair
begin
context
  fixes g1 :: 'g1 and g2 :: 'g2
  assumes sub: "subgraph g1 g2"
begin

lemma sub_step': "A.step g1 x y \<Longrightarrow> B.step g2 x y"
  using sub unfolding subgraph_def A.step_def B.step_def by blast

context
  fixes gv1 :: "'g1 \<Rightarrow> bool"
  assumes S1: "StepValid pg1" and S2: "StepValid pg2" and G1: "gv1 g1"
begin
lemma sub_reachable: "A.reachable g1 x y \<Longrightarrow> B.reachable g2 x y"
  unfolding A.reachable_def B.reachable_def
  by (rule rtranclp_mono[THEN predicate2D]) (auto intro: sub_step')

lemma sub_reachable_tl: "A.reachable_tl P g1 x y \<Longrightarrow> B.reachable_tl P g2 x y"
  unfolding A.reachable_tl_def B.reachable_tl_def
  by (rule rtranclp_mono[THEN predicate2D]) (auto simp: A.step_tl_def B.step_tl_def intro: sub_step')

lemma sub_reachable_without:
  assumes R: "A.reachable_without g1 e x y"
  shows "B.reachable_without g2 e x y"
proof -
  have M: "A.step_without g1 e \<le> B.step_without g2 e"
  proof (rule predicate2I)
    fix a b assume "A.step_without g1 e a b"
    then obtain f where S: "A.step_aux g1 f a b" and N: "e \<noteq> f"
      unfolding A.step_without_def by blast
    have T: "B.step_aux g2 f a b" using sub S unfolding subgraph_def by blast
    show "B.step_without g2 e a b" unfolding B.step_without_def using T N by blast
  qed
  show ?thesis unfolding B.reachable_without_def
    by (rule rtranclp_mono[THEN predicate2D, OF M R[unfolded A.reachable_without_def]])
qed
end

context
  fixes gv1 :: "'g1 \<Rightarrow> bool" and gv2 :: "'g2 \<Rightarrow> bool"
  assumes N: "NoEmptyEdge pg1 gv1" and U: "StepUniqueUndirected pg2 gv2"
    and G1: "gv1 g1" and G2: "gv2 g2"
begin
interpretation N: NoEmptyEdge pg1 gv1 by fact
interpretation U: StepUniqueUndirected pg2 gv2 by fact

lemma sub_reverse:
  assumes S: "B.step_aux g2 e x y" and E: "A.evalid g1 e"
  shows "A.step_aux g1 e x y \<or> A.step_aux g1 e y x"
proof -
  obtain a b where AB: "A.step_aux g1 e a b" using N.no_empty_edge[OF G1 E] by blast
  have B: "B.step_aux g2 e a b" using sub AB unfolding subgraph_def by blast
  show ?thesis using U.step_aux_unique_undirected[OF G2 S B] AB by blast
qed

context
  assumes S: "StepValid pg1"
begin
interpretation S: StepValid pg1 by fact
lemma evalid_sub_vvalid1: "B.step_aux g2 e u v \<Longrightarrow> A.evalid g1 e \<Longrightarrow> A.vvalid g1 v"
  using sub_reverse S.step_vvalid1 S.step_vvalid2 by blast
lemma evalid_sub_vvalid2: "B.step_aux g2 e u v \<Longrightarrow> A.evalid g1 e \<Longrightarrow> A.vvalid g1 u"
  using sub_reverse S.step_vvalid1 S.step_vvalid2 by blast
end
end

context
  fixes gv1 :: "'g1 \<Rightarrow> bool"
  assumes N: "NoEmptyEdge pg1 gv1" and G1: "gv1 g1" and S2: "StepValid pg2"
begin
interpretation N: NoEmptyEdge pg1 gv1 by fact
interpretation S2: StepValid pg2 by fact
lemma sub_evalid: "A.evalid g1 e \<Longrightarrow> B.evalid g2 e"
  using N.no_empty_edge[OF G1] sub S2.step_evalid unfolding subgraph_def by blast
end
end
end

context Graph
begin
context
  fixes g1 g2 :: 'g and u v :: 'v and e :: 'e
  assumes ADD: "addEdge pg pg g1 g2 u v e"
begin
interpretation ADD: addEdge pg pg g1 g2 u v e by fact

lemma addEdge_subgraph: "Graph_Pair.subgraph pg pg g1 g2"
  unfolding Graph_Pair.subgraph_def using ADD.addEdge_step_aux by blast

lemma addEdge_new_step_aux:
  "step_aux g2 a x y \<Longrightarrow> a \<noteq> e \<Longrightarrow> step_aux g1 a x y"
  using ADD.addEdge_step_aux by blast

lemma addEdge_new_step_uv: "step_aux g2 e u v"
  by (simp add: ADD.addEdge_step_aux)

lemma addEdge_new_step_vu:
  assumes U: "UndirectedGraph pg"
  shows "step_aux g2 e v u"
  by (simp add: ADD.addEdge_step_aux)

lemma addEdge_new_vertex_is_leaf:
  assumes S: "StepValid pg" and N: "\<not> vvalid g1 v"
  shows "\<exists>!x. \<exists>a. step_aux g2 a x v"
proof -
  interpret S: StepValid pg by fact
  show ?thesis by (rule ex1I[where a=u])
    (use addEdge_new_step_uv N ADD.addEdge_step_aux S.step_vvalid2 in \<open>blast+\<close>)
qed

lemma addEdge_vlist_permutation:
  assumes U: "vvalid g1 u" and N: "\<not> vvalid g1 v"
    and D1: "distinct vs1" and V1: "\<And>x. x \<in> set vs1 \<longleftrightarrow> vvalid g1 x"
    and D2: "distinct vs2" and V2: "\<And>x. x \<in> set vs2 \<longleftrightarrow> vvalid g2 x"
  shows "mset vs2 = mset (v # vs1)"
proof -
  have D: "distinct (v # vs1)" using N D1 V1 by auto
  have EQ: "set vs2 = set (v # vs1)" using U V1 V2 ADD.addEdge_vvalid by auto
  show ?thesis using set_eq_iff_mset_eq_distinct[OF D2 D] EQ by blast
qed

lemma addEdge_elist_permutation:
  assumes N: "\<not> evalid g1 e"
    and D1: "distinct es1" and E1: "\<And>a. a \<in> set es1 \<longleftrightarrow> evalid g1 a"
    and D2: "distinct es2" and E2: "\<And>a. a \<in> set es2 \<longleftrightarrow> evalid g2 a"
  shows "mset es2 = mset (e # es1)"
proof -
  have D: "distinct (e # es1)" using N D1 E1 by auto
  have EQ: "set es2 = set (e # es1)" using E1 E2 ADD.addEdge_evalid by auto
  show ?thesis using set_eq_iff_mset_eq_distinct[OF D2 D] EQ by blast
qed
end
end

context Destruct1nPath
begin
context
  fixes g1 g2 :: 'g and u v :: 'v and e :: 'e
  assumes ADD: "addEdge pg pg g1 g2 u v e"
begin
interpretation ADD: addEdge pg pg g1 g2 u v e by fact

lemma addEdge_valid_epath_old_to_new:
  "valid_epath g1 x p y \<Longrightarrow> valid_epath g2 x p y"
  unfolding isabelle_epath_walk_iff
  by (induction p arbitrary: x) (auto simp: ADD.addEdge_step_aux)

lemma addEdge_valid_epath_new_to_old:
  "valid_epath g2 x p y \<Longrightarrow> e \<notin> set p \<Longrightarrow> valid_epath g1 x p y"
  unfolding isabelle_epath_walk_iff
  by (induction p arbitrary: x) (auto simp: ADD.addEdge_step_aux)

context
  assumes SV: "StepValid pg" and NV: "\<not> vvalid g1 v"
begin
interpretation SV: StepValid pg by fact

lemma addEdge_no_epath_from_new_without_edge:
  assumes P: "valid_epath g2 v p x" and N: "e \<notin> set p"
  shows "x = v"
proof -
  have W: "valid_epath g1 v p x" by (rule addEdge_valid_epath_new_to_old[OF P N])
  show ?thesis
  proof (cases p)
    case Nil then show ?thesis using W valid_epath_nil_inv by blast
  next
    case (Cons a ps)
    obtain y where "step_aux g1 a v y" using valid_epath_cons_inv W Cons by blast
    then show ?thesis using SV.step_vvalid1 NV by blast
  qed
qed

lemma addEdge_no_epath_to_new_without_edge:
  assumes U: "UndirectedGraph pg" and P: "valid_epath g2 x p v" and N: "e \<notin> set p"
  shows "x = v"
proof -
  have R: "valid_epath g2 v (rev p) x" by (rule valid_epath_rev[OF U P])
  show ?thesis by (rule addEdge_no_epath_from_new_without_edge[OF R]) (use N in simp)
qed

private lemma isabelle_new_edge_split:
  assumes P: "is_simple_epath g2 x p y" and E: "e \<in> set p"
  shows "\<exists>l1 l2 a b. p = l1 @ e # l2 \<and> valid_epath g2 x l1 a \<and> step_aux g2 e a b \<and>
    valid_epath g2 b l2 y \<and> e \<notin> set l1 \<and> e \<notin> set l2"
proof -
  obtain l1 l2 where EQ: "p = l1 @ e # l2" using E by (auto dest: split_list)
  have VP: "valid_epath g2 x (l1 @ e # l2) y" and D: "distinct (l1 @ e # l2)"
    using P EQ unfolding is_simple_epath_def by auto
  obtain a where A: "valid_epath g2 x l1 a" and R: "valid_epath g2 a (e # l2) y"
    using valid_epath_app_inv[OF VP] by blast
  obtain b where S: "step_aux g2 e a b" and B: "valid_epath g2 b l2 y"
    using valid_epath_cons_inv[OF R] by blast
  show ?thesis using EQ A S B D by auto
qed

context
  assumes UG: "UndirectedGraph pg" and NE: "\<not> evalid g1 e"
begin

lemma addEdge_simple_epath_old_endpoints_not_in_new_edge:
  assumes X: "x \<noteq> v" and Y: "y \<noteq> v" and P: "is_simple_epath g2 x p y"
  shows "e \<notin> set p"
proof
  assume "e \<in> set p"
  then obtain l1 l2 a b where A: "valid_epath g2 x l1 a" and E: "step_aux g2 e a b"
    and B: "valid_epath g2 b l2 y" and N1: "e \<notin> set l1" and N2: "e \<notin> set l2"
    using isabelle_new_edge_split[OF P] by blast
  have OLD: "\<not> step_aux g1 e a b" using SV.step_evalid NE by blast
  have C: "(a = u \<and> b = v) \<or> (a = v \<and> b = u)" using E OLD by (simp add: ADD.addEdge_step_aux)
  show False
  proof (cases "b = v")
    case True
    have "y = v" by (rule addEdge_no_epath_from_new_without_edge[OF _ N2]) (use B True in simp)
    then show False using Y by blast
  next
    case False
    then have "a = v" using C by blast
    have "x = v" by (rule addEdge_no_epath_to_new_without_edge[OF UG _ N1]) (use A \<open>a = v\<close> in simp)
    then show False using X by blast
  qed
qed

lemma addEdge_simple_cycle_not_in_new_edge:
  assumes VU: "vvalid g1 u" and P: "is_simple_epath g2 x p x"
  shows "e \<notin> set p"
proof
  assume "e \<in> set p"
  then obtain l1 l2 a b where A: "valid_epath g2 x l1 a" and E: "step_aux g2 e a b"
    and B: "valid_epath g2 b l2 x" and N1: "e \<notin> set l1" and N2: "e \<notin> set l2"
    using isabelle_new_edge_split[OF P] by blast
  have OLD: "\<not> step_aux g1 e a b" using SV.step_evalid NE by blast
  have C: "(a = u \<and> b = v) \<or> (a = v \<and> b = u)" using E OLD by (simp add: ADD.addEdge_step_aux)
  have UV: "u = v"
  proof (cases "a = u \<and> b = v")
    case True
    have XV: "x = v" by (rule addEdge_no_epath_from_new_without_edge[OF _ N2]) (use B True in simp)
    show ?thesis by (rule addEdge_no_epath_from_new_without_edge[OF _ N1]) (use A True XV in simp)
  next
    case False
    then have AB: "a = v" "b = u" using C by blast+
    have XV: "x = v" by (rule addEdge_no_epath_to_new_without_edge[OF UG _ N1]) (use A AB in simp)
    show ?thesis by (rule addEdge_no_epath_to_new_without_edge[OF UG _ N2]) (use B AB XV in simp)
  qed
  show False using VU NV UV by blast
qed
end

end
end
end

context FiniteGraph
begin
lemma vlist_bijective: "VListBijective pg gvalid cleaned_listV"
  by (rule finite_graph_vlist_bijective)
interpretation vlist_bijective: VListBijective pg gvalid cleaned_listV
  by (rule vlist_bijective)
end

context
  fixes pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool" and listV :: "'g \<Rightarrow> 'v list"
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid"
    and FG: "FiniteGraph pg listV gvalid" and SG: "SimpleGraph pg gvalid"
begin
interpretation FE: FiniteEGraph pg "FiniteGraph_Operations.listE_from_finite_graph pg listV" gvalid
  by (rule finite_graph_finite_egraph[OF SV NE SG FG])
lemma elist_bijective: "EListBijective pg gvalid FE.cleaned_listE"
  by (rule FE.finite_egraph_elist_bijective)
interpretation elist_bijective: EListBijective pg gvalid FE.cleaned_listE
  by (rule elist_bijective)
end

context Graph
begin
context
  fixes g1 g2 :: 'g and u v :: 'v and e :: 'e
  assumes ADD: "addEdge pg pg g1 g2 u v e"
begin
interpretation ADD: addEdge pg pg g1 g2 u v e by fact
lemma addEdge2_vvalid_iff:
  "vvalid g1 u \<Longrightarrow> vvalid g1 v \<Longrightarrow> (vvalid g2 x \<longleftrightarrow> vvalid g1 x)"
  using ADD.addEdge_vvalid by blast

lemma addEdge2_evalid_iff: "evalid g2 a \<longleftrightarrow> evalid g1 a \<or> a = e"
  by (rule ADD.addEdge_evalid)

lemma addEdge2_old_step: "step_aux g1 a x y \<Longrightarrow> step_aux g2 a x y"
  by (simp add: ADD.addEdge_step_aux)

lemma addEdge2_new_step_uv: "step_aux g2 e u v"
  by (simp add: ADD.addEdge_step_aux)

lemma addEdge2_new_step_vu: "step_aux g2 e v u"
  by (simp add: ADD.addEdge_step_aux)

lemma addEdge2_keep_step: "step_aux g2 a x y \<Longrightarrow> a \<noteq> e \<Longrightarrow> step_aux g1 a x y"
  by (simp add: ADD.addEdge_step_aux)
end
end

context FiniteGraph
begin
lemma addEdge2_vlist_permutation:
  assumes G1: "gvalid g1" and G2: "gvalid g2" and U: "vvalid g1 u" and V: "vvalid g1 v"
    and ADD: "addEdge pg pg g1 g2 u v e"
  shows "mset (cleaned_listV g2) = mset (cleaned_listV g1)"
proof -
  interpret VL: VListBijective pg gvalid cleaned_listV by (rule vlist_bijective)
  have E: "set (cleaned_listV g2) = set (cleaned_listV g1)"
    using VL.bijective_vertices[OF G1] VL.bijective_vertices[OF G2]
      addEdge2_vvalid_iff[OF ADD U V] by auto
  show ?thesis using E set_eq_iff_mset_eq_distinct[OF VL.bijective_listV_NoDup[OF G2] VL.bijective_listV_NoDup[OF G1]] by blast
qed
end

context
  fixes pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool" and listV :: "'g \<Rightarrow> 'v list"
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid"
    and FG: "FiniteGraph pg listV gvalid" and SG: "SimpleGraph pg gvalid"
begin
interpretation FE: FiniteEGraph pg "FiniteGraph_Operations.listE_from_finite_graph pg listV" gvalid
  by (rule finite_graph_finite_egraph[OF SV NE SG FG])
interpretation EL: EListBijective pg gvalid FE.cleaned_listE
  by (rule elist_bijective[OF SV NE FG SG])

lemma addEdge2_elist_permutation:
  assumes G1: "gvalid g1" and G2: "gvalid g2" and N: "\<not> graph_basic.evalid pg g1 e"
    and ADD: "addEdge pg pg g1 g2 u v e"
  shows "mset (FE.cleaned_listE g2) = mset (e # FE.cleaned_listE g1)"
  by (rule Graph.addEdge_elist_permutation[OF ADD N EL.bijective_listE_NoDup[OF G1] _ EL.bijective_listE_NoDup[OF G2]])
    (use EL.bijective_edges[OF G1] EL.bijective_edges[OF G2] in auto)
end

context Destruct1nPath
begin
lemma addEdge2_valid_epath:
  "addEdge pg pg g1 g2 u v e \<Longrightarrow> valid_epath g1 x p y \<Longrightarrow> valid_epath g2 x p y"
  by (rule addEdge_valid_epath_old_to_new)

lemma addEdge2_valid_epath_new_to_old:
  "addEdge pg pg g1 g2 u v e \<Longrightarrow> valid_epath g2 x p y \<Longrightarrow> e \<notin> set p \<Longrightarrow> valid_epath g1 x p y"
  by (rule addEdge_valid_epath_new_to_old)

lemma addEdge2_edge_not_in_old_path:
  assumes SV: "StepValid pg" and NE: "\<not> evalid g1 e" and P: "valid_epath g1 x p y"
  shows "e \<notin> set p"
proof -
  interpret SV: StepValid pg by fact
  show ?thesis using P
  proof (induction p arbitrary: x)
    case Nil then show ?case by simp
  next
    case (Cons a p)
    obtain z where E: "step_aux g1 a x z" and W: "valid_epath g1 z p y"
      using valid_epath_cons_inv[OF Cons.prems] by blast
    have "e \<noteq> a" using SV.step_evalid[OF E] NE by blast
    then show ?case using Cons.IH[OF W] by simp
  qed
qed

lemma addEdge2_cycle_without_new_edge_simple:
  assumes SU: "StepUniqueUndirected pg gvalid" and UG: "UndirectedGraph pg" and G2: "gvalid g2"
    and NE: "\<not> evalid g1 e" and ADD: "addEdge pg pg g1 g2 u v e"
    and P: "is_simple_epath g2 z p z" and IN: "e \<in> set p"
  shows "\<exists>q. is_simple_epath g1 u q v \<and> (\<forall>a. a \<in> set q \<longleftrightarrow> a \<in> set p \<and> a \<noteq> e)"
proof -
  interpret SU: StepUniqueUndirected pg gvalid by fact
  obtain l1 l2 where EQ: "p = l1 @ e # l2" using IN by (auto dest: split_list)
  have VP: "valid_epath g2 z (l1 @ e # l2) z" and D: "distinct (l1 @ e # l2)"
    using P EQ unfolding is_simple_epath_def by auto
  obtain a where A: "valid_epath g2 z l1 a" and R: "valid_epath g2 a (e # l2) z"
    using valid_epath_app_inv[OF VP] by blast
  obtain b where E: "step_aux g2 e a b" and B: "valid_epath g2 b l2 z"
    using valid_epath_cons_inv[OF R] by blast
  have UV: "step_aux g2 e u v" by (rule addEdge2_new_step_uv[OF ADD])
  have C: "(a = u \<and> b = v) \<or> (a = v \<and> u = b)"
    by (rule SU.step_aux_unique_undirected[OF G2 E UV])
  have N: "e \<notin> set (l2 @ l1)" and DD: "distinct (l2 @ l1)" using D by (auto simp: distinct_append)
  have W2: "valid_epath g2 b (l2 @ l1) a" by (rule valid_epath_app[OF B A])
  have W1: "valid_epath g1 b (l2 @ l1) a" by (rule addEdge2_valid_epath_new_to_old[OF ADD W2 N])
  have SET: "\<And>x. x \<in> set (l2 @ l1) \<longleftrightarrow> x \<in> set p \<and> x \<noteq> e"
    using D EQ by auto
  show ?thesis
  proof (cases "a = u \<and> b = v")
    case True
    have W: "valid_epath g1 u (rev (l2 @ l1)) v" using valid_epath_rev[OF UG W1] True by simp
    show ?thesis by (intro exI[where x="rev (l2 @ l1)"])
      (use W DD SET in \<open>auto simp: is_simple_epath_def\<close>)
  next
    case False
    then have AB: "a = v" "b = u" using C by blast+
    show ?thesis by (intro exI[where x="l2 @ l1"])
      (use W1 DD SET AB in \<open>auto simp: is_simple_epath_def\<close>)
  qed
qed
end

end
