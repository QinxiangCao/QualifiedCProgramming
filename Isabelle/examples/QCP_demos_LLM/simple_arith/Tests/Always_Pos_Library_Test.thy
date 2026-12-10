theory Always_Pos_Library_Test
  imports Always_pos_lib
begin

lemma discriminant_examples:
  "Always_pos 1 0 1 = 1"
  "Always_pos 1 2 1 = 0"
  "Always_pos 0 0 (-1) = 0"
  "Always_pos (-1) 0 (-1) = 0"
  by (simp_all add: Always_pos_def)

ML \<open>
  val th = @{thm Always_pos_def};
  val _ = if Thm.nprems_of th = 0 andalso null (Thm_Deps.all_oracles [th]) then ()
    else error "Definition premise or oracle dependency";
  val body = XML.Elem (("case_library",[("oracle_count","0"),("premises","0")]),
    Term_XML.Encode.term_raw (Thm.prop_of th));
  val _ = Export.export @{theory} (Path.binding0 (Path.explode "case_library/kernel.xml"))
    [XML.Text (XML.string_of body)];
\<close>
end
