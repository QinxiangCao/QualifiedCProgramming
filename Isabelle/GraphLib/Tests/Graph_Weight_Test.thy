theory Graph_Weight_Test
  imports "GraphLib.tree" "GraphLib.Graph_Weight_Facts"
begin

definition one_edge_enum :: "bool \<Rightarrow> nat list" where
  "one_edge_enum g = [0]"

definition reference_weight :: "bool \<Rightarrow> nat \<Rightarrow> int option" where
  "reference_weight r e = Some (if r then 7 else -3)"

interpretation W: TotalWeight_Operations one_edge_enum reference_weight .

lemma reference_graph_not_candidate_graph:
  "W.total_weight True False = Some 7 \<and> W.total_weight False True = Some (-3)"
  by (simp add: W.total_weight_def one_edge_enum_def reference_weight_def Z_op_plus_def)

lemma none_weight_absorbs:
  "Zlist_sum [Some (-2), None, Some 5] = None"
  by (simp add: Zlist_sum_def Z_op_plus_def)

lemma negative_weights_are_not_clipped:
  "Zlist_sum [Some (-2), Some 5] = Some 3"
  by (simp add: Zlist_sum_def Z_op_plus_def)

lemma nonnegative_edges_includes_unused_labels:
  "\<not> EdgeWeight.nonnegative_edges (\<lambda>_::unit. \<lambda>e::nat. Some (if e = 0 then -1 else 0)) ()"
  unfolding EdgeWeight.nonnegative_edges_def
  by (auto simp: Z_op_le_def)

lemma infinity_minimum_can_have_witnesses:
  "min_value_of_subset_with_default Z_op_le (\<lambda>_::nat. True) (\<lambda>_. None) None None"
  by (simp add: isabelle_Z_min_default_iff Z_op_le_refl)

ML \<open>
  val _ = List.app (fn name =>
    if Thm.nprems_of (Proof_Context.get_thm @{context} name) = 0 then ()
    else error ("Weight computation acquired a law premise: " ^ name))
    ["EdgeWeight.epath_weight_def", "TotalWeight_Operations.total_weight_def",
     "MST_Operations.is_mst_def", "GraphValidity_Operations.connected_subgraph_eq_def"];
\<close>

end
