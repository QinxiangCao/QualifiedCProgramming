theory Graph_Storage_Test
  imports SimpleC_SL.SL_GraphLib
begin

lemma matrix_cell_direction:
  "GraphLibCoreSig.matrix_cell [[10,11],[20,21]] (99::int) 1 0 = 20"
  unfolding GraphLibCoreSig.matrix_cell_def Znth_def by simp

lemma matrix_cell_missing_row:
  "GraphLibCoreSig.matrix_cell [[10,11]] (99::int) 3 0 = 99"
  unfolding GraphLibCoreSig.matrix_cell_def Znth_def by simp

lemma matrix_cell_negative_column:
  "GraphLibCoreSig.matrix_cell [[10,11]] (99::int) 0 (-1) = 10"
  unfolding GraphLibCoreSig.matrix_cell_def Znth_def by simp

lemma matrix_cell_polymorphic:
  "GraphLibCoreSig.matrix_cell [[True,False]] True 0 1 = False"
  unfolding GraphLibCoreSig.matrix_cell_def Znth_def by simp

lemma matrix_shape_square:
  "GraphLibCoreSig.matrix_shape 2 [[1,2],[3,4::int]]"
  unfolding GraphLibCoreSig.matrix_shape_def GraphLibCoreSig.vertex_index_def Zlength_def
proof (intro conjI allI impI)
  show "int (length [[1,2],[3,4::int]]) = 2" by simp
next
  fix i :: int
  assume "0 \<le> i \<and> i < 2"
  then have "i = 0 \<or> i = 1" by presburger
  then show "int (length (Znth i [[1,2],[3,4::int]] [])) = 2"
    unfolding Znth_def by auto
qed

lemma rectangular_not_square:
  "\<not> GraphLibCoreSig.matrix_shape 2 [[1],[2::int]]"
  unfolding GraphLibCoreSig.matrix_shape_def GraphLibCoreSig.vertex_index_def Zlength_def
  by (auto simp: Znth_def dest!: spec[where x=0])

lemma empty_shape:
  "GraphLibCoreSig.matrix_shape 0 ([]::int list list)"
  unfolding GraphLibCoreSig.matrix_shape_def GraphLibCoreSig.vertex_index_def Zlength_def Znth_def by simp

lemma negative_size_not_shape:
  "\<not> GraphLibCoreSig.matrix_shape (-1) (rows::'a list list)"
  unfolding GraphLibCoreSig.matrix_shape_def Zlength_def by simp

interpretation Bool: GraphLibCoreSig.BooleanMatrixGraphModelLib
  "GraphLibCoreSig.matrix_layout.matrix_size :: int GraphLibCoreSig.matrix_layout \<Rightarrow> int"
  GraphLibCoreSig.matrix_layout.matrix_rows
  "\<lambda>_ _. {} :: unit set"
  "\<lambda>_::unit. 1" "\<lambda>_. True" "\<lambda>_ v. v = 0" "\<lambda>_ _ _. True"
  by unfold_locales

lemma boolean_model_one:
  "Bool.MCore.model () (GraphLibCoreSig.mkMatrixLayout 1 [[1]])"
  unfolding GraphLibCoreSig.MatrixGraphModelLib.model_def
    GraphLibCoreSig.MatrixGraphModelLib.cells_valid_def GraphLibCoreSig.MatrixGraphModelLib.cell_def
    GraphLibCoreSig.BooleanMatrixGraphView.storage_size_def
    GraphLibCoreSig.BooleanMatrixGraphView.cell_default_def
    GraphLibCoreSig.BooleanMatrixGraphView.cell_valid_def
    GraphLibCoreSig.BooleanMatrixGraphView.cell_view_def
    GraphLibCoreSig.BooleanMatrixGraphView.graph_view_def
    GraphLibCoreSig.BooleanMatrixGraphView.view_rel_def
    GraphLibCoreSig.bit_cell_def GraphLibCoreSig.matrix_shape_def
    GraphLibCoreSig.matrix_cell_def GraphLibCoreSig.vertex_index_def Zlength_def Znth_def
  by (auto simp: Int.int_eq_iff; presburger)

lemma boolean_graph_laws:
  "GraphLibCoreSig.BOOLEAN_MATRIX_GRAPH (\<lambda>_::unit. 1) (\<lambda>_. True) (\<lambda>_ v. v = 0)"
  by unfold_locales (simp add: GraphLibCoreSig.vertex_index_def)

lemma boolean_model_active_bit:
  "GraphLibCoreSig.bit_cell (Bool.MCore.cell (GraphLibCoreSig.mkMatrixLayout 1 [[1]]) 0 0)"
  by (rule Bool.model_bit_cell[OF boolean_graph_laws boolean_model_one]) simp_all

lemma non_bit_model_rejected:
  "\<not> Bool.MCore.model () (GraphLibCoreSig.mkMatrixLayout 1 [[2]])"
proof
  assume H: "Bool.MCore.model () (GraphLibCoreSig.mkMatrixLayout 1 [[2]])"
  have "GraphLibCoreSig.bit_cell
    (Bool.MCore.cell (GraphLibCoreSig.mkMatrixLayout 1 [[2]]) 0 0)"
    by (rule Bool.model_bit_cell[OF boolean_graph_laws H]) simp_all
  then show False
    unfolding GraphLibCoreSig.MatrixGraphModelLib.cell_def GraphLibCoreSig.matrix_cell_def
      GraphLibCoreSig.BooleanMatrixGraphView.cell_default_def GraphLibCoreSig.bit_cell_def
      Znth_def by simp
qed

context
  fixes rows :: "'a list list" and d e :: 'a
begin

interpretation D: GraphLibCoreSig.MatrixGraphModelLib
  "\<lambda>_::unit. 0" "\<lambda>_. rows" "\<lambda>_ _. {}::unit set"
  "\<lambda>_::bool. 0" "\<lambda>_. True" "\<lambda>_ _. False" d
  "\<lambda>_. True" "\<lambda>_. (0::nat)" "\<lambda>_ _ _. 1" "(\<le>)"
  by unfold_locales

interpretation E: GraphLibCoreSig.MatrixGraphModelLib
  "\<lambda>_::unit. 0" "\<lambda>_. rows" "\<lambda>_ _. {}::unit set"
  "\<lambda>_::bool. 0" "\<lambda>_. True" "\<lambda>_ _. False" e
  "\<lambda>_. True" "\<lambda>_. (0::nat)" "\<lambda>_ _ _. 1" "(\<ge>)"
  by unfold_locales

lemma default_instances_independent:
  assumes "d \<noteq> e"
  shows "D.cell () (Zlength rows) 0 \<noteq> E.cell () (Zlength rows) 0"
  using assms unfolding GraphLibCoreSig.MatrixGraphModelLib.cell_def GraphLibCoreSig.matrix_cell_def Znth_def Zlength_def
  by simp

lemma unused_graph_argument_preserved:
  "D.cells_valid True () = D.cells_valid False ()"
  unfolding GraphLibCoreSig.MatrixGraphModelLib.cells_valid_def by simp

end

interpretation V: GraphLibCoreSig.MatrixGraphModelLib
  "\<lambda>_::unit. 1" "\<lambda>_. [[False]]" "\<lambda>_ _. {}::unit set"
  "\<lambda>_::nat. 1" "\<lambda>_. True" "\<lambda>_ v. v = 0" False
  "\<lambda>_. True" "\<lambda>_. (0::nat)" "\<lambda>_ _ _. 1" "(\<le>)"
  by unfold_locales

interpretation W: GraphLibCoreSig.MatrixGraphModelLib
  "\<lambda>_::unit. 1" "\<lambda>_. [[False]]" "\<lambda>_ _. {}::unit set"
  "\<lambda>_::nat. 1" "\<lambda>_. True" "\<lambda>_ v. v = 0" False
  "\<lambda>_. True" "\<lambda>_. (0::nat)" "\<lambda>_ _ _. 1" "(\<ge>)"
  by unfold_locales

lemma arbitrary_view_relation_independent:
  "V.model 0 () \<and> \<not> W.model 0 ()"
  unfolding GraphLibCoreSig.MatrixGraphModelLib.model_def
    GraphLibCoreSig.MatrixGraphModelLib.cells_valid_def
    GraphLibCoreSig.matrix_shape_def GraphLibCoreSig.vertex_index_def Zlength_def Znth_def
  by (auto; presburger)

context GraphLibCoreSig.MatrixRowsRepLib_Internal
begin
lemma contiguous_square_instance:
  "matrix_rep n matrix rows = CellArray2.full matrix n n rows"
  by (rule matrix_rep_def)
end

context GraphLibCoreSig.MatrixPtrRowsRepLib_Internal
begin
lemma row_pointer_instance:
  "matrix_rep n matrix rows = CellPtrArray2.full matrix n rows"
  by (rule matrix_rep_def)
end

ML \<open>
val thy = @{theory};
val expected = ["SimpleC_SL.GraphLibCore", "SimpleC_SL.SL_GraphLib"];
val actual = map (Context.theory_name {long=true}) (Theory.ancestors_of thy);
val _ = List.app (fn name => if member (op =) actual name then ()
  else error ("Missing graph storage ancestor: " ^ name)) expected;
fun storage_owner name =
  member (op =) expected (#theory_long_name
    (Name_Space.the_entry (Facts.space_of (Global_Theory.facts_of thy)) name));
val facts = Global_Theory.all_thms_of thy false
  |> filter (storage_owner o fst o fst);
val _ = List.app (fn ((name, _), th) =>
  if null (Thm_Deps.all_oracles [th]) then () else error ("Oracle: " ^ name)) facts;
val definitions = facts |> filter (String.isSuffix "_def" o fst o fst);
val _ = List.app (fn ((name, _), th) =>
  if Thm.nprems_of th = 0 andalso null (Thm.hyps_of th) then ()
  else error ("Law premise on computation: " ^ name)) definitions;
val _ = writeln ("Graph storage: " ^ string_of_int (length facts) ^
  " facts, " ^ string_of_int (length definitions) ^ " zero-premise definitions; oracle 0");
\<close>



end
