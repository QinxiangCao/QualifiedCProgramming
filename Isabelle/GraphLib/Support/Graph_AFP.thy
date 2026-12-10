theory Graph_AFP
  imports "GraphLib.epath" "Graph_Theory.Arc_Walk"
begin

context Graph
begin
definition afp_digraph :: "'g \<Rightarrow> ('v, 'e) pre_digraph" where
  "afp_digraph g = \<lparr>Digraph.pre_digraph.verts = {v. vvalid g v}, Digraph.pre_digraph.arcs = {e. evalid g e},
    Digraph.pre_digraph.tail = (\<lambda>e. fst (SOME uv. step_aux g e (fst uv) (snd uv))),
    Digraph.pre_digraph.head = (\<lambda>e. snd (SOME uv. step_aux g e (fst uv) (snd uv)))\<rparr>"
end

locale AFP_Directed = StepValid pg + NoEmptyEdge pg gvalid + StepUniqueDirected pg gvalid
  for pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool" +
  fixes g :: 'g
  assumes valid_graph: "gvalid g"
begin

lemma chosen_endpoints:
  assumes E: "evalid g e"
  shows "step_aux g e (Digraph.pre_digraph.tail (afp_digraph g) e) (Digraph.pre_digraph.head (afp_digraph g) e)"
proof -
  have "\<exists>uv. step_aux g e (fst uv) (snd uv)"
    using no_empty_edge[OF valid_graph E] by auto
  then have "step_aux g e (fst (SOME uv. step_aux g e (fst uv) (snd uv)))
    (snd (SOME uv. step_aux g e (fst uv) (snd uv)))" by (rule someI_ex)
  then show ?thesis by (simp add: afp_digraph_def)
qed

lemma step_iff_afp_arc:
  "step_aux g e u v \<longleftrightarrow> e \<in> Digraph.pre_digraph.arcs (afp_digraph g) \<and>
    Digraph.pre_digraph.tail (afp_digraph g) e = u \<and> Digraph.pre_digraph.head (afp_digraph g) e = v"
proof
  assume S: "step_aux g e u v"
  have E: "evalid g e" using step_evalid[OF S] .
  have UV: "Digraph.pre_digraph.tail (afp_digraph g) e = u \<and> Digraph.pre_digraph.head (afp_digraph g) e = v"
    by (rule step_aux_unique[OF valid_graph chosen_endpoints[OF E] S])
  show "e \<in> Digraph.pre_digraph.arcs (afp_digraph g) \<and> Digraph.pre_digraph.tail (afp_digraph g) e = u \<and>
    Digraph.pre_digraph.head (afp_digraph g) e = v" using E UV by (simp add: afp_digraph_def)
next
  assume "e \<in> Digraph.pre_digraph.arcs (afp_digraph g) \<and> Digraph.pre_digraph.tail (afp_digraph g) e = u \<and>
    Digraph.pre_digraph.head (afp_digraph g) e = v"
  then show "step_aux g e u v" using chosen_endpoints by (auto simp: afp_digraph_def)
qed

sublocale afp: wf_digraph "afp_digraph g"
proof unfold_locales
  fix e assume E: "e \<in> Digraph.pre_digraph.arcs (afp_digraph g)"
  have EV: "evalid g e" using E by (simp add: afp_digraph_def)
  have V: "vvalid g (Digraph.pre_digraph.tail (afp_digraph g) e)"
    by (rule step_vvalid1[OF chosen_endpoints[OF EV]])
  show "Digraph.pre_digraph.tail (afp_digraph g) e \<in> Digraph.pre_digraph.verts (afp_digraph g)"
    using V by (simp add: afp_digraph_def)
next
  fix e assume E: "e \<in> Digraph.pre_digraph.arcs (afp_digraph g)"
  have EV: "evalid g e" using E by (simp add: afp_digraph_def)
  have V: "vvalid g (Digraph.pre_digraph.head (afp_digraph g) e)"
    by (rule step_vvalid2[OF chosen_endpoints[OF EV]])
  show "Digraph.pre_digraph.head (afp_digraph g) e \<in> Digraph.pre_digraph.verts (afp_digraph g)"
    using V by (simp add: afp_digraph_def)
qed

lemma afp_arcs_ends:
  "arcs_ends (afp_digraph g) = {(u,v). step g u v}"
  unfolding arcs_ends_def arc_to_ends_def step_def
  using step_iff_afp_arc by force

lemma reachable_iff_afp:
  assumes "vvalid g u" "vvalid g v"
  shows "Graph.reachable pg g u v \<longleftrightarrow> Digraph.reachable (afp_digraph g) u v"
proof -
  have R: "Digraph.reachable (afp_digraph g) u v \<longleftrightarrow>
    (u,v) \<in> {(x,y). step g x y}\<^sup>*"
    unfolding afp.reachable_conv afp_arcs_ends
    using assms by (simp add: afp_digraph_def)
  show ?thesis unfolding Graph.reachable_def R rtrancl_def by simp
qed

lemma edge_walk_iff_afp:
  assumes U: "vvalid g u"
  shows "edge_walk (step_aux g) u p v \<longleftrightarrow> afp.awalk u p v"
  using U
proof (induction p arbitrary: u)
  case Nil then show ?case
    by (simp only: edge_walk.simps afp.awalk_Nil_iff) (simp add: afp_digraph_def)
next
  case (Cons e es)
  have V: "e \<in> Digraph.pre_digraph.arcs (afp_digraph g) \<Longrightarrow>
    vvalid g (Digraph.pre_digraph.head (afp_digraph g) e)"
    using step_vvalid2[OF chosen_endpoints] by (simp add: afp_digraph_def)
  show ?case using Cons.IH V
    by (auto simp: afp.awalk_Cons_iff step_iff_afp_arc)
qed

context
  fixes pd :: "('g, 'v, 'e, 'p) path_data" and empty_path :: "'v \<Rightarrow> 'p"
    and single_path :: "'v \<Rightarrow> 'v \<Rightarrow> 'e \<Rightarrow> 'p"
    and concat_path :: "'p \<Rightarrow> 'p \<Rightarrow> 'p"
    and destruct_path :: "'g \<Rightarrow> 'p \<Rightarrow> ('p, 'e, 'v) PathConsView"
  assumes DP: "Destruct1nPath pg pd empty_path single_path concat_path destruct_path"
begin
interpretation P: Destruct1nPath pg pd empty_path single_path concat_path destruct_path by fact

lemma valid_epath_iff_afp:
  "vvalid g u \<Longrightarrow> P.valid_epath g u p v \<longleftrightarrow> afp.awalk u p v"
  using P.isabelle_epath_walk_iff edge_walk_iff_afp by blast
end

end
end
