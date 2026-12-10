theory Algorithm_Tests
  imports "Algorithms.Floyd" "Algorithms.Dijkstra" "Algorithms.DFS" "Algorithms.Prim" "Algorithms.Kruskal"
begin

interpretation EQ: Mapping "(=) :: nat \<Rightarrow> nat \<Rightarrow> bool" .
interpretation NEVER: Mapping "\<lambda>(_::nat) _. False" .

lemma mapping_selected_dictionary:
  "EQ.t_set (\<lambda>_. (3::int)) 1 7 1 = 7"
  "NEVER.t_set (\<lambda>_. (3::int)) 1 7 1 = 3"
  "EQ.t_set (\<lambda>_. (3::int)) 1 7 2 = 3"
  by (simp_all add: Mapping.t_set_def)

lemma mapping_overwrite_order:
  "EQ.t_set (EQ.t_set m k a) k b = EQ.t_set m k b"
  by (rule ext) (simp add: Mapping.t_set_def)

context Mapping
begin
lemma mapping_local_notation:
  "(k !-> v; m) = t_set m k v" by simp
end

context
begin
unbundle Algorithm_MapLib.map_scope
lemma empty_map_notation: "(_ !-> v) k = v" by (simp add: Algorithm_MapLib.t_empty_def)
end

definition empty_graph_data :: "(unit,nat,nat) graph_data" where
  "empty_graph_data = \<lparr>vvalid=(\<lambda>_ _. False), evalid=(\<lambda>_ _. False), step_aux=(\<lambda>_ _ _ _. False)\<rparr>"

definition empty_path_data :: "(unit,nat,nat,unit) path_data" where
  "empty_path_data = \<lparr>path_valid=(\<lambda>_ _. False), vertex_in_path=(\<lambda>_. []),
    head=(\<lambda>_. 0), tail=(\<lambda>_. 0), edge_in_path=(\<lambda>_. [])\<rparr>"

interpretation F: Floyd_Operations "(=)" empty_graph_data empty_path_data "\<lambda>_ _. None" "()" .
interpretation D: Dijkstra_Operations "(=)" empty_graph_data empty_path_data "\<lambda>_ _. None" "()" 0 .
interpretation N: Dijkstra_Operations "\<lambda>_ _. False" empty_graph_data empty_path_data "\<lambda>_ _. None" "()" 0 .
interpretation V: DFS_Operations empty_graph_data "()" .

lemma dijkstra_initial_state_and_dictionary:
  "Dijkstra.visited D.initSt v = False"
  "Dijkstra.dist D.initSt 0 = Some 0"
  "Dijkstra.dist D.initSt 1 = None"
  "Dijkstra.dist N.initSt 0 = None"
  by (simp_all add: Dijkstra_Operations.initSt_def)

lemma floyd_update_negative_and_infinite:
  assumes IK: "Floyd.dist s (0,1)=Some (-3)" and KJ: "Floyd.dist s (1,2)=Some 1"
    and IJ: "Floyd.dist s (0,2)=None"
  shows "F.update_dist 0 2 1 s () (s\<lparr>Floyd.dist := (Floyd.dist s)((0,2):=Some (-2))\<rparr>)"
  using assms by (auto simp: Floyd_Operations.update_dist_def Mapping.t_set_def update'_def update_def
    Z_op_min_def Z_op_plus_def fun_eq_iff)

lemma dfs_visit_preserves_and_adds:
  "V.visit v s () (\<lambda>x. s x \<or> x=v)"
  by (simp add: DFS_Operations.visit_def update'_def update_def)

lemma record_update_instances:
  "(s::nat Floyd.St)\<lparr>Floyd.dist := Floyd.dist s\<rparr> = s"
  "(t::nat Dijkstra.St)\<lparr>Dijkstra.visited := Dijkstra.visited t, Dijkstra.dist := Dijkstra.dist t\<rparr> = t"
  "(u::unit Prim.St)\<lparr>Prim.graph_in_state := Prim.graph_in_state u\<rparr> = u"
  "(v::unit Kruskal.St)\<lparr>Kruskal.graph_in_state := Kruskal.graph_in_state v\<rparr> = v"
  by simp_all

ML \<open>
  val definitions = [@{thm F.update_dist_def}, @{thm D.initSt_def}, @{thm V.DFS_def},
    @{thm Prim_Operations.Prim_def}, @{thm Prim_Operations.Prim2_def}, @{thm Kruskal_Operations.Kruskal_def}];
  val _ = if forall (fn th => Thm.nprems_of th=0) definitions then () else error "Calculation has law premises";
\<close>

end
