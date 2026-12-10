theory GraphLib_Test
  imports "GraphLib.graph_basic"
begin

lemma graph_value_roundtrip:
  "\<lparr>vvalid = vvalid pg, evalid = evalid pg, step_aux = step_aux pg\<rparr> = pg"
  by (cases pg) simp

lemma filtered_last_occurrence:
  "valid_NoDup_list (\<lambda>x::int. x \<ge> 0) [1, 2, -1, 1, 2, 0] = [1, 2, 0]"
  by simp

lemma invalid_vertices_not_enumerated:
  "valid_NoDup_list (\<lambda>_::nat. False) [0, 0, 1] = []"
  by simp

ML \<open>
  val names = ["FiniteGraph_Operations.cleaned_listV_def",
    "FiniteEGraph_Operations.cleaned_listE_def",
    "Graph.edge_between_list_def", "Graph.raw_listE_from_vlist_def",
    "FiniteGraph_Operations.listE_from_finite_graph_def",
    "VListBijective_Operations.vertex_num_def", "EListBijective_Operations.edge_num_def"];
  val _ = List.app (fn name =>
    if Thm.nprems_of (Proof_Context.get_thm @{context} name) = 0 then ()
    else error ("Computation acquired a law premise: " ^ name)) names;
\<close>

end
