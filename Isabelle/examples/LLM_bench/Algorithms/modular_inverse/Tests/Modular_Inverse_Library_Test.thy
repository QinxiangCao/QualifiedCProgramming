theory Modular_Inverse_Library_Test
  imports modular_inverse_lib
begin

lemma inverse_examples:
  "ModularInverse 2 5 3"
  "ModularInverse 2 5 (-2)"
  "\<not> ModularInverse 2 4 3"
  "ModularInverse 1 0 1"
  by (auto simp: ModularInverse_def) presburger+

ML \<open>
  val th = @{thm ModularInverse_def};
  val _ = if Thm.nprems_of th = 0 then () else error "Definition has law premises";
  val _ = if null (Thm_Deps.all_oracles [th]) then () else error "Library oracle dependency";
  val name = @{const_name ModularInverse};
  val body = XML.Elem (("case_library",[("oracle_count","0"),("premises","0")]),
    [XML.Elem (("constant",[("name",name)]),Term_XML.Encode.typ (Sign.the_const_type @{theory} name)),
     XML.Elem (("theorem",[]),Term_XML.Encode.term_raw (Thm.prop_of th))]);
  val _ = Export.export @{theory} (Path.binding0 (Path.explode "case_library/kernel.xml"))
    [XML.Text (XML.string_of body)];
\<close>
end
