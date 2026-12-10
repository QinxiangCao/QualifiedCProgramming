theory Path_Interface_Test
  imports "GraphLib.path"
begin

definition loop_graph :: "(unit, unit, bool) graph_data" where
  "loop_graph = \<lparr>vvalid = (\<lambda>_ _. True), evalid = (\<lambda>_ _. True), step_aux = (\<lambda>_ _ _ _. True)\<rparr>"

definition loop_paths :: "(unit, unit, bool, bool list) path_data" where
  "loop_paths = \<lparr>path_valid = (\<lambda>_ _. True), vertex_in_path = (\<lambda>p. replicate (Suc (length p)) ()),
    head = (\<lambda>_. ()), tail = (\<lambda>_. ()), edge_in_path = id\<rparr>"

definition cons_view :: "bool list \<Rightarrow> (bool list, bool, unit) PathConsView" where
  "cons_view p = (case p of [] \<Rightarrow> DestructBase1n () | e # es \<Rightarrow> DestructStep1n es () () e)"

definition snoc_view :: "bool list \<Rightarrow> (bool list, bool, unit) PathSnocView" where
  "snoc_view p = (if p = [] then DestructBasen1 () else DestructStepn1 (butlast p) () () (last p))"

interpretation PC: PathConstruction loop_graph loop_paths "\<lambda>_. []" "\<lambda>_ _ e. [e]" "(@)"
  by unfold_locales
    (auto simp: loop_graph_def loop_paths_def Graph.vpath_iff_epath_prop_def tl_error_def
      replicate_add add.commute add.left_commute add.assoc)

interpretation DC: Destruct1nPath loop_graph loop_paths "\<lambda>_. []" "\<lambda>_ _ e. [e]" "(@)" "\<lambda>_. cons_view"
  by unfold_locales
    (auto simp: loop_graph_def loop_paths_def Graph.vpath_iff_epath_prop_def tl_error_def
      PathConstruction_Operations.path_cons_spec_def cons_view_def
      replicate_add add.commute add.left_commute add.assoc split: list.splits)

interpretation DS: Destructn1Path loop_graph loop_paths "\<lambda>_. []" "\<lambda>_ _ e. [e]" "(@)" "\<lambda>_. snoc_view"
  by unfold_locales
    (auto simp: loop_graph_def loop_paths_def Graph.vpath_iff_epath_prop_def tl_error_def
      PathConstruction_Operations.path_snoc_spec_def snoc_view_def
      replicate_add add.commute add.left_commute add.assoc split: if_splits)

interpretation PX: PathExtensionality loop_graph loop_paths
  by unfold_locales
    (auto simp: loop_graph_def loop_paths_def Graph.vpath_iff_epath_prop_def tl_error_def)

lemma constructor_induction_certificate:
  "PathInd1n loop_graph loop_paths (\<lambda>_. []) (\<lambda>_ _ e. [e]) (@) DC.Destruct1n2PathInd1n"
  by (rule DC.Destruct1n2PathInd1n_valid)

lemma snoc_induction_certificate:
  "PathIndn1 loop_graph loop_paths (\<lambda>_. []) (\<lambda>_ _ e. [e]) (@) DS.Destructn12PathIndn1"
  by (rule DS.Destructn12PathIndn1_valid)

lemma ordered_cons_decomposition:
  "DC.Destruct1n2PathInd1n () X DestructBase1n (\<lambda>u v e q _. DestructStep1n q u v e) [False, True] =
    DestructStep1n [True] () () False"
  unfolding DC.Destruct1n2PathInd1n_def recursion_operations.recurse_def
  by (simp add: cons_view_def loop_paths_def numeral_eq_Suc)

lemma ordered_snoc_decomposition:
  "DS.Destructn12PathIndn1 () X DestructBasen1 (\<lambda>u v e q _. DestructStepn1 q u v e) [False, True] =
    DestructStepn1 [False] () () True"
  unfolding DS.Destructn12PathIndn1_def recursion_operations.recurse_def
  by (simp add: snoc_view_def loop_paths_def numeral_eq_Suc)

ML \<open>
  val computations = [
    "PathConstruction_Operations.path_cons_spec_def", "PathConstruction_Operations.path_snoc_spec_def",
    "Destruct1nPath_Operations.Destruct1n2PathInd1n_def", "Destructn1Path_Operations.Destructn12PathIndn1_def",
    "PathInd1n_Cons_Operations.build_1npath_via_ind1n_def",
    "PathIndn1_Snoc_Operations.build_n1path_via_indn1_def",
    "PathInd1n_Snoc_Operations.build_n1path_via_ind1n_def",
    "PathIndn1_Cons_Operations.build_1npath_via_indn1_def"];
  val _ = List.app (fn name =>
    if Thm.nprems_of (Proof_Context.get_thm @{context} name) = 0 then ()
    else error ("Path computation has a law premise: " ^ name)) computations;
  val thys = @{theory} :: Theory.ancestors_of @{theory}
    |> filter (String.isPrefix "GraphLib." o Context.theory_name {long=true});
  val prefixes = map (fn thy => Context.theory_name {long=false} thy ^ ".") thys;
  val entries = maps (fn thy => Global_Theory.all_thms_of thy true) thys
    |> filter (fn ((name, _), th) =>
      String.isPrefix "GraphLib." (Context.theory_name {long=true} (Thm.theory_of_thm th))
      orelse exists (fn prefix => String.isPrefix prefix name) prefixes);
  val bad = filter (fn (_, th) => not (null (Thm_Deps.all_oracles [th]))) entries;
  val _ = if null bad then () else error ("GraphLib oracle dependency: " ^
    commas (map (fst o fst) bad));
\<close>

end
