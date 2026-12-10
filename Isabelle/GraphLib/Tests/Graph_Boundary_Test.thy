theory Graph_Boundary_Test
  imports "GraphLib.reachable_restricted" "GraphLib.bfs_dist" "GraphLib.Graph_Syntax"
begin

definition empty_graph :: "(unit, nat, nat) graph_data" where
  "empty_graph = \<lparr>vvalid = (\<lambda>_ _. False), evalid = (\<lambda>_ _. False), step_aux = (\<lambda>_ _ _ _. False)\<rparr>"

interpretation empty: StepValid empty_graph by unfold_locales (simp_all add: empty_graph_def)

lemma invalid_vertex_reflexivity:
  "\<not> graph_basic.vvalid empty_graph () x \<and> Graph.reachable empty_graph () x x"
  by (simp add: empty_graph_def Graph.reachable_def)

lemma empty_graph_no_nontrivial_path:
  "Graph.reachable empty_graph () x y \<longleftrightarrow> x = y"
proof
  assume "Graph.reachable empty_graph () x y"
  then show "x = y" unfolding Graph.reachable_def
    by (induction rule: rtranclp_induct) (auto simp: Graph.step_def empty_graph_def)
next
  assume "x = y"
  then show "Graph.reachable empty_graph () x y" by (simp add: Graph.reachable_def)
qed

definition forward_graph :: "(unit, nat, nat) graph_data" where
  "forward_graph = \<lparr>vvalid = (\<lambda>_ _. True), evalid = (\<lambda>_ _. True), step_aux = (\<lambda>_ e x y. x = e \<and> y = Suc e)\<rparr>"

definition backward_graph :: "(unit, nat, nat) graph_data" where
  "backward_graph = \<lparr>vvalid = (\<lambda>_ _. True), evalid = (\<lambda>_ _. True), step_aux = (\<lambda>_ e x y. y = e \<and> x = Suc e)\<rparr>"

interpretation forward: StepValid forward_graph by unfold_locales (simp_all add: forward_graph_def)
interpretation backward: StepValid backward_graph by unfold_locales (simp_all add: backward_graph_def)

lemma independent_directions:
  "Graph.step forward_graph () 0 1 \<and> \<not> Graph.step backward_graph () 0 1"
  by (simp add: Graph.step_def forward_graph_def backward_graph_def)

lemma infinite_vertex_carrier: "infinite {x. graph_basic.vvalid forward_graph () x}"
  by (simp add: forward_graph_def)

lemma equality_method_parameters:
  fixes x y :: nat
  shows "x = y \<or> x \<noteq> y"
  by (destruct_equality x y)

lemma equality_method_substitution:
  fixes x y :: nat
  assumes "x = y \<Longrightarrow> P x" and "x \<noteq> y \<Longrightarrow> P x"
  shows "P x"
  using assms by (destruct_equality x y)

end
