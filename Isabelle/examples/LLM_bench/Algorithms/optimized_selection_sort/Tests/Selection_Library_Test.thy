theory Selection_Library_Test
  imports optimized_selection_sort_lib
begin

lemma minimum_examples:
  "\<not> selection_minimum [] 0"
  "selection_minimum [3,3] 3"
  "selection_minimum [-2,3] (-2)"
  "\<not> selection_minimum [-2,3] 3"
  by (auto simp: selection_minimum_def MaxMin.min_value_of_subset_def MaxMin.min_object_of_subset_def)

lemma permutation_keeps_multiplicity:
  "\<not> optimized_selection_sort_result [1,1] [1]"
  "optimized_selection_sort_result [2,1,1] [1,1,2]"
  by (simp_all add: optimized_selection_sort_result_def add_ac)

ML \<open>
  val thy = @{theory};
  val facts=[@{thm selection_minimum_def},@{thm selection_minimum_index},@{thm optimized_selection_sort_result_def}];
  val _=if map Thm.nprems_of facts = [0,2,0] then () else error "Source premise budget changed";
  val _=if null (Thm_Deps.all_oracles facts) then () else error "Library oracle dependency";
  val names=[@{const_name selection_minimum},@{const_name optimized_selection_sort_result}];
  fun node n attrs body=XML.Elem((n,attrs),body);
  val body=node "case_library" [("oracle_count","0")]
    [node "constants" [] (map (fn name=>node "constant" [("name",name)]
      (Term_XML.Encode.typ (Sign.the_const_type thy name))) names),
     node "theorems" [] (map_index (fn (i,th)=>node "theorem" [("ordinal",string_of_int(i+1)),
       ("premises",string_of_int(Thm.nprems_of th))] (Term_XML.Encode.term_raw (Thm.prop_of th))) facts)];
  val _=Export.export thy (Path.binding0 (Path.explode "case_library/kernel.xml")) [XML.Text (XML.string_of body)];
\<close>
end
