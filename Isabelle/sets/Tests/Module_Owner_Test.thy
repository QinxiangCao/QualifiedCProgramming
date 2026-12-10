theory Module_Owner_Test
  imports SetsClass.SetsClass
begin

unbundle SetsNotation.scope

ML \<open>
  val thy = @{theory};

  val expected_types =
    ["SetElement.SetsEle.PRE_SETS_ELE",
     "SetElement.SetsEle.SETS_ELE"];
  val obsolete_types =
    ["SetElement.PRE_SETS_ELE", "SetElement.SETS_ELE"];
  val expected_locales =
    ["SetsDomain.Sets.SETS_Core", "SetsDomain.Sets.SETS_Index",
     "SetsDomain.Sets.SETS_Aux", "SetsDomain.Sets.SETS",
     "SetsDomain.Sets", "RelsDomain.Rels.ACCUM",
     "RelsDomain.Rels.PRE_RELS", "RelsDomain.Rels.RELS",
     "RelsDomain.ListConn"];
  val obsolete_locales =
    ["SetsDomain.SETS", "RelsDomain.ACCUM", "RelsDomain.RELS"];
  val expected_constants =
    ["SetElement.SetsEle.PRE_SETS_ELE_Operations.lift_In_aux",
     "SetElement.SetsEle.PRE_SETS_ELE_Operations.lift_set_transfer_aux",
     "SetsDomain.Sets.general_union", "SetsDomain.Sets.general_intersect",
     "SetsDomain.Sets.lift_full", "SetsDomain.Sets.projB",
     "RelsDomain.NatFuncConn.natfunc_app",
     "RelsDomain.StreamConn.stream_app"];
  val obsolete_constants =
    ["SetElement.lift_In_aux", "SetsDomain.SETS.general_union",
     "RelsDomain.natfunc_app", "RelsDomain.stream_app"];

  val _ = List.app (fn name =>
    if Sign.declared_tyname thy name then ()
    else error ("missing source module type owner: " ^ name)) expected_types;
  val _ = List.app (fn name =>
    if Sign.declared_tyname thy name then
      error ("obsolete flattened type owner remains: " ^ name) else ()) obsolete_types;
  val _ = List.app (fn name =>
    if Locale.defined thy name then ()
    else error ("missing source module locale owner: " ^ name)) expected_locales;
  val _ = List.app (fn name =>
    if Locale.defined thy name then
      error ("obsolete flattened locale owner remains: " ^ name) else ()) obsolete_locales;
  val _ = List.app (fn name =>
    if Sign.declared_const thy name then ()
    else error ("missing source module constant owner: " ^ name)) expected_constants;
  val _ = List.app (fn name =>
    if Sign.declared_const thy name then
      error ("obsolete flattened constant owner remains: " ^ name) else ()) obsolete_constants;
\<close>

end
