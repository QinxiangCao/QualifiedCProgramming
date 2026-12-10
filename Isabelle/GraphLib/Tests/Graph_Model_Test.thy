theory Graph_Model_Test
  imports "GraphLib.tarjan" "GraphLib.Graph_AFP"
begin

definition two_tree :: "(bool, unit) RootedTreeType" where
  "two_tree = \<lparr>vset = (\<lambda>_. True), theroot = False, parent = (\<lambda>_. False),
    edge = (\<lambda>v. if v then Some () else None), listV = [False, True]\<rparr>"

lemma two_tree_laws: "RootedTreeProp two_tree"
  by unfold_locales
    (auto simp: two_tree_def split: if_splits intro: r_into_rtranclp)

context
  includes tarjan_tree_syntax
begin
lemma tree_projection_notation:
  "two_tree.(vset) True \<and> two_tree.(root) = False \<and>
    two_tree.(parent) True = False \<and> two_tree.(edge) True = Some ()"
  by (simp add: two_tree_def)
end

definition one_edge_original :: "(bool, unit) OriginalGraphType" where
  "one_edge_original = \<lparr>original_vvalid = (\<lambda>_. True), original_step = (\<lambda>_. True),
    original_step_fst = (\<lambda>_. False), original_step_snd = (\<lambda>_. True),
    original_listV = [True, False, True]\<rparr>"

lemma original_laws_allow_repeated_enumeration: "OriginalGraphProp one_edge_original"
  by unfold_locales (simp_all add: one_edge_original_def)

lemma original_edge_is_bidirectional:
  "step_aux OriginalGraph_graph one_edge_original () False True \<and>
    step_aux OriginalGraph_graph one_edge_original () True False"
  by (simp add: OriginalGraph_graph_def original_step_aux_def one_edge_original_def)

lemma tree_edge_is_directed:
  "step_aux Rootedtree_graph two_tree () False True \<and>
    \<not> step_aux Rootedtree_graph two_tree () True False"
  by (simp add: Rootedtree_graph_def rt_step_aux_def two_tree_def)

definition labelled_edge :: "(unit, nat, nat) graph_data" where
  "labelled_edge = \<lparr>vvalid = (\<lambda>_ v. v = 0 \<or> v = 1),
    evalid = (\<lambda>_ e. e = 42), step_aux = (\<lambda>_ e u v. e = 42 \<and> u = 0 \<and> v = 1)\<rparr>"

interpretation directed: AFP_Directed labelled_edge "\<lambda>_. True" "()"
  by unfold_locales (auto simp: labelled_edge_def)

lemma edge_and_vertex_roles_are_independent:
  "step_aux labelled_edge () 42 0 1 \<and> \<not> step_aux labelled_edge () 0 42 1"
  by (simp add: labelled_edge_def)

lemma afp_edge_list_preserved:
  "directed.afp.awalk 0 [42] 1"
  using directed.edge_walk_iff_afp[of 0 "[42]" 1]
  by (simp add: labelled_edge_def)

lemma invalid_zero_step_boundary:
  "Graph.reachable labelled_edge () 99 99 \<and>
    \<not> Digraph.reachable (Graph.afp_digraph labelled_edge ()) 99 99"
proof -
  have N: "\<not> Digraph.reachable (Graph.afp_digraph labelled_edge ()) 99 99"
    by (simp only: directed.afp.reachable_conv)
      (simp add: Graph.afp_digraph_def labelled_edge_def)
  show ?thesis using N by (simp add: Graph.reachable_def)
qed

ML \<open>
  val defs = ["tarjan.original_step_aux_def", "tarjan.OriginalGraph_graph_def",
    "tarjan.rt_vvalid_def", "tarjan.rt_evalid_def", "tarjan.rt_step_aux_def",
    "tarjan.Rootedtree_graph_def", "Tarjan_Operations.step_without_tree_def",
    "Tarjan_Operations.low_tree_def", "Tarjan_Operations.is_low_v_def",
    "Tarjan_Operations.low_valid_v_def", "Graph.afp_digraph_def"];
  val _ = List.app (fn n =>
    if Thm.nprems_of (Proof_Context.get_thm @{context} n) = 0 then ()
    else error ("Unexpected computation premise: " ^ n)) defs;
\<close>

end
