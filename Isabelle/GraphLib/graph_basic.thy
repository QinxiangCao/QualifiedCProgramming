theory graph_basic
  imports "ListLib.Positional" "MaxMinLib.MaxMin_Interface"
begin

record ('g, 'v, 'e) graph_data =
  vvalid :: "'g \<Rightarrow> 'v \<Rightarrow> bool"
  evalid :: "'g \<Rightarrow> 'e \<Rightarrow> bool"
  step_aux :: "'g \<Rightarrow> 'e \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool"

locale Graph =
  fixes pg :: "('g, 'v, 'e) graph_data"
begin
abbreviation vvalid where "vvalid \<equiv> graph_basic.vvalid pg"
abbreviation evalid where "evalid \<equiv> graph_basic.evalid pg"
abbreviation step_aux where "step_aux \<equiv> graph_basic.step_aux pg"
end

locale GValid = fixes gvalid :: "'g \<Rightarrow> bool"

locale StepValid = Graph pg for pg :: "('g, 'v, 'e) graph_data" +
  assumes step_vvalid1: "step_aux g e x y \<Longrightarrow> vvalid g x"
    and step_vvalid2: "step_aux g e x y \<Longrightarrow> vvalid g y"
    and step_evalid: "step_aux g e x y \<Longrightarrow> evalid g e"

locale NoEmptyEdge = Graph pg + GValid gvalid
  for pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool" +
  assumes no_empty_edge: "gvalid g \<Longrightarrow> evalid g e \<Longrightarrow> \<exists>x y. step_aux g e x y"

locale UndirectedGraph = Graph pg for pg :: "('g, 'v, 'e) graph_data" +
  assumes step_sym: "step_aux g e x y \<Longrightarrow> step_aux g e y x"

locale StepUniqueDirected = Graph pg + GValid gvalid
  for pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool" +
  assumes step_aux_unique: "gvalid g \<Longrightarrow> step_aux g e x1 y1 \<Longrightarrow>
    step_aux g e x2 y2 \<Longrightarrow> x1 = x2 \<and> y1 = y2"

locale StepUniqueUndirected = Graph pg + GValid gvalid
  for pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool" +
  assumes step_aux_unique_undirected: "gvalid g \<Longrightarrow> step_aux g e x1 y1 \<Longrightarrow>
    step_aux g e x2 y2 \<Longrightarrow> (x1 = x2 \<and> y1 = y2) \<or> (x1 = y2 \<and> x2 = y1)"

locale SimpleGraph = Graph pg + GValid gvalid
  for pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool" +
  assumes no_multiple_edge: "gvalid g \<Longrightarrow> step_aux g e1 x y \<Longrightarrow>
      step_aux g e2 x y \<Longrightarrow> e1 = e2"
    and no_self_loop: "gvalid g \<Longrightarrow> \<not> step_aux g e x x"

locale FiniteGraph_Operations = Graph pg
  for pg :: "('g, 'v, 'e) graph_data" + fixes listV :: "'g \<Rightarrow> 'v list"

locale FiniteGraph = FiniteGraph_Operations pg listV + GValid gvalid
  for pg :: "('g, 'v, 'e) graph_data" and listV :: "'g \<Rightarrow> 'v list"
    and gvalid :: "'g \<Rightarrow> bool" +
  assumes finite_vertices: "gvalid g \<Longrightarrow> vvalid g v \<Longrightarrow> v \<in> set (listV g)"

fun valid_NoDup_list :: "('a \<Rightarrow> bool) \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "valid_NoDup_list P [] = []"
| "valid_NoDup_list P (x # xs) =
    (let ys = valid_NoDup_list P xs in if P x \<and> x \<notin> set ys then x # ys else ys)"

lemma valid_NoDup_list_NoDup: "distinct (valid_NoDup_list P xs)"
  by (induction xs) (auto simp: Let_def)

lemma valid_NoDup_list_spec:
  "x \<in> set (valid_NoDup_list P xs) \<longleftrightarrow> x \<in> set xs \<and> P x"
  by (induction xs) (auto simp: Let_def)

locale VListBijective_Operations = fixes bijective_listV :: "'g \<Rightarrow> 'v list"

locale VListBijective = Graph pg + GValid gvalid + VListBijective_Operations bijective_listV
  for pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool"
    and bijective_listV :: "'g \<Rightarrow> 'v list" +
  assumes bijective_listV_NoDup: "gvalid g \<Longrightarrow> distinct (bijective_listV g)"
    and bijective_vertices: "gvalid g \<Longrightarrow> v \<in> set (bijective_listV g) \<longleftrightarrow> vvalid g v"

context FiniteGraph_Operations
begin
definition cleaned_listV :: "'g \<Rightarrow> 'v list" where
  "cleaned_listV g = valid_NoDup_list (vvalid g) (listV g)"
end

context FiniteGraph
begin
lemma finite_graph_vlist_bijective: "VListBijective pg gvalid cleaned_listV"
  by unfold_locales
    (auto simp: cleaned_listV_def valid_NoDup_list_spec
      intro: valid_NoDup_list_NoDup finite_vertices)
end

locale FiniteEGraph_Operations = Graph pg
  for pg :: "('g, 'v, 'e) graph_data" + fixes listE :: "'g \<Rightarrow> 'e list"

locale FiniteEGraph = FiniteEGraph_Operations pg listE + GValid gvalid
  for pg :: "('g, 'v, 'e) graph_data" and listE :: "'g \<Rightarrow> 'e list"
    and gvalid :: "'g \<Rightarrow> bool" +
  assumes finite_edges: "gvalid g \<Longrightarrow> evalid g e \<Longrightarrow> e \<in> set (listE g)"

locale EListBijective_Operations = fixes bijective_listE :: "'g \<Rightarrow> 'e list"

locale EListBijective = Graph pg + GValid gvalid + EListBijective_Operations bijective_listE
  for pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool"
    and bijective_listE :: "'g \<Rightarrow> 'e list" +
  assumes bijective_listE_NoDup: "gvalid g \<Longrightarrow> distinct (bijective_listE g)"
    and bijective_edges: "gvalid g \<Longrightarrow> e \<in> set (bijective_listE g) \<longleftrightarrow> evalid g e"

context FiniteEGraph_Operations
begin
definition cleaned_listE :: "'g \<Rightarrow> 'e list" where
  "cleaned_listE g = valid_NoDup_list (evalid g) (listE g)"
end

context FiniteEGraph
begin
lemma finite_egraph_elist_bijective: "EListBijective pg gvalid cleaned_listE"
  by unfold_locales
    (auto simp: cleaned_listE_def valid_NoDup_list_spec
      intro: valid_NoDup_list_NoDup finite_edges)
end

context Graph
begin
definition edge_between_list :: "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> 'e list" where
  "edge_between_list g x y =
    (if \<exists>e. step_aux g e x y then [SOME e. step_aux g e x y] else [])"

definition raw_listE_from_vlist :: "'g \<Rightarrow> 'v list \<Rightarrow> 'e list" where
  "raw_listE_from_vlist g vl = concat (map (\<lambda>x.
    concat (map (\<lambda>y. edge_between_list g x y) vl)) vl)"
end

context SimpleGraph
begin
lemma edge_between_list_intro:
  assumes G: "gvalid g" and E: "step_aux g e x y"
  shows "e \<in> set (edge_between_list g x y)"
proof -
  have ex: "\<exists>a. step_aux g a x y" using E by blast
  have chosen: "step_aux g (SOME a. step_aux g a x y) x y"
    by (rule someI_ex[OF ex])
  have "(SOME a. step_aux g a x y) = e"
    by (rule no_multiple_edge[OF G chosen E])
  then show ?thesis unfolding edge_between_list_def using ex by simp
qed

lemma raw_listE_from_vlist_intro:
  assumes "gvalid g" "x \<in> set vl" "y \<in> set vl" "step_aux g e x y"
  shows "e \<in> set (raw_listE_from_vlist g vl)"
  using edge_between_list_intro[OF assms(1,4)] assms(2,3)
  unfolding raw_listE_from_vlist_def by auto
end

context FiniteGraph_Operations
begin
definition listE_from_finite_graph :: "'g \<Rightarrow> 'e list" where
  "listE_from_finite_graph g = raw_listE_from_vlist g (listV g)"
end

context
  fixes pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool"
    and listV :: "'g \<Rightarrow> 'v list"
  assumes SV: "StepValid pg" and NE: "NoEmptyEdge pg gvalid"
    and SG: "SimpleGraph pg gvalid" and FG: "FiniteGraph pg listV gvalid"
begin
interpretation SV: StepValid pg by fact
interpretation NE: NoEmptyEdge pg gvalid by fact
interpretation SG: SimpleGraph pg gvalid by fact
interpretation FG: FiniteGraph pg listV gvalid by fact

lemma finite_graph_finite_egraph:
  "FiniteEGraph pg (FiniteGraph_Operations.listE_from_finite_graph pg listV) gvalid"
proof
  fix g e
  assume G: "gvalid g" and E: "evalid pg g e"
  obtain x y where XY: "step_aux pg g e x y"
    using NE.no_empty_edge[OF G E] by blast
  show "e \<in> set (FiniteGraph_Operations.listE_from_finite_graph pg listV g)"
    unfolding FG.listE_from_finite_graph_def
    by (rule SG.raw_listE_from_vlist_intro[OF G
      FG.finite_vertices[OF G SV.step_vvalid1[OF XY]]
      FG.finite_vertices[OF G SV.step_vvalid2[OF XY]] XY])
qed
end

context VListBijective_Operations
begin
definition vertex_num :: "'g \<Rightarrow> int" where
  "vertex_num g = Zlength (bijective_listV g)"
end

context EListBijective_Operations
begin
definition edge_num :: "'g \<Rightarrow> int" where
  "edge_num g = Zlength (bijective_listE g)"
end

end
