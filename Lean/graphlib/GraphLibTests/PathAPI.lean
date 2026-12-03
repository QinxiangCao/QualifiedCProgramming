import GraphLib.reachable.path
import Lean.Util.CollectAxioms

#check GraphLib.vpath_iff_epath_prop
#check GraphLib.Path
#check GraphLib.EmptyPath
#check GraphLib.SinglePath
#check GraphLib.ConcatPath
#check GraphLib.PathConsView
#check GraphLib.path_cons_spec
#check GraphLib.Destruct1nPath
#check GraphLib.PathSnocView
#check GraphLib.path_snoc_spec
#check GraphLib.Destructn1Path
#check GraphLib.PathInd1n
#check GraphLib.PathIndn1
#check GraphLib.PathExtensionality
#check GraphLib.Some_inversion
#check GraphLib.Some_injection
#check GraphLib.path_valid_vertex_not_nil
#check GraphLib.empty_path_edge
#check GraphLib.Destruct1n2PathInd1n
#check GraphLib.Destructn12PathIndn1
#check GraphLib.build_1npath_via_ind1n
#check GraphLib.PathInd1n2Destruct1nPath
#check GraphLib.build_n1path_via_indn1
#check GraphLib.PathIndn12Destructn1Path
#check GraphLib.path_concat_head_elim
#check GraphLib.path_concat_tail_elim
#check GraphLib.path_concat_assoc
#check GraphLib.path_concat_id_l
#check GraphLib.path_concat_id_r
#check GraphLib.build_n1path_via_ind1n
#check GraphLib.PathInd1n2Destructn1Path
#check GraphLib.build_1npath_via_indn1
#check GraphLib.PathIndn12Destruct1nPath
#check GraphLib.vpath_iff_epath_length
#check GraphLib.vpath_iff_epath_step
#check GraphLib.Build_vpath_iff_epath_prop
#check GraphLib.path_valid
#check GraphLib.vertex_in_path
#check GraphLib.head
#check GraphLib.head_valid
#check GraphLib.tail
#check GraphLib.tail_valid
#check GraphLib.edge_in_path
#check GraphLib.vpath_iff_epath
#check GraphLib.Build_Path
#check GraphLib.empty_path
#check GraphLib.empty_path_valid
#check GraphLib.empty_path_vertex
#check GraphLib.Build_EmptyPath
#check GraphLib.single_path
#check GraphLib.single_path_valid
#check GraphLib.single_path_vertex
#check GraphLib.single_path_edge
#check GraphLib.Build_SinglePath
#check GraphLib.concat_path
#check GraphLib.concat_path_valid
#check GraphLib.concat_path_vertex
#check GraphLib.concat_path_edge
#check GraphLib.Build_ConcatPath
#check GraphLib.DestructBase1n
#check GraphLib.DestructStep1n
#check GraphLib.DestructBasen1
#check GraphLib.DestructStepn1
#check GraphLib.destruct_1n_path
#check GraphLib.destruct_1n_spec
#check GraphLib.Build_Destruct1nPath
#check GraphLib.destruct_n1_path
#check GraphLib.destruct_n1_spec
#check GraphLib.Build_Destructn1Path
#check GraphLib.path_ind1n
#check GraphLib.Build_PathInd1n
#check GraphLib.path_indn1
#check GraphLib.Build_PathIndn1
#check GraphLib.path_ext
#check GraphLib.Build_PathExtensionality

open Lean GraphLib

private def outerBinders : Expr -> List BinderInfo
  | .forallE _ _ body info => info :: outerBinders body
  | .mdata _ body => outerBinders body
  | _ => []

private def resultSort : Expr -> Option Level
  | .forallE _ _ body _ => resultSort body
  | .mdata _ body => resultSort body
  | .sort level => some level
  | _ => none

run_cmd do
  let env <- getEnv
  for name in [``Path, ``EmptyPath, ``SinglePath, ``ConcatPath, ``Destruct1nPath,
      ``Destructn1Path, ``PathInd1n, ``PathIndn1, ``PathExtensionality] do
    unless isClass env name do throwError "expected source class: {name}"
  if isClass env ``vpath_iff_epath_prop then throwError "source Record is not a class"
  for (name, prop) in [( ``vpath_iff_epath_prop, true), (``PathExtensionality, true),
      (``Path, false), (``EmptyPath, false), (``SinglePath, false), (``ConcatPath, false),
      (``Destruct1nPath, false), (``Destructn1Path, false), (``PathInd1n, false),
      (``PathIndn1, false), (``PathConsView, false), (``PathSnocView, false)] do
    let some level := resultSort (← getConstInfo name).type
      | throwError "missing result sort: {name}"
    unless (if prop then level.isZero else level.isNeverZero) do
      throwError "source Prop/Type sort mismatch: {name}"
  -- Coq About/Arguments: count omitted parameters separately from explicit arguments.
  let projections : List (Name × Nat × Nat) := [
    (``vpath_iff_epath_length, 5, 4), (``vpath_iff_epath_step, 5, 12),
    (``path_valid, 7, 2), (``vertex_in_path, 7, 1), (``head, 7, 1), (``head_valid, 7, 3),
    (``tail, 7, 1), (``tail_valid, 7, 3), (``edge_in_path, 7, 1), (``vpath_iff_epath, 7, 3),
    (``empty_path, 8, 1), (``empty_path_valid, 8, 2), (``empty_path_vertex, 8, 1),
    (``single_path, 8, 3), (``single_path_valid, 8, 5), (``single_path_vertex, 8, 3),
    (``single_path_edge, 8, 3), (``concat_path, 8, 2), (``concat_path_valid, 8, 6),
    (``concat_path_vertex, 8, 2), (``concat_path_edge, 8, 2),
    (``destruct_1n_path, 11, 3), (``destruct_1n_spec, 11, 3),
    (``destruct_n1_path, 11, 3), (``destruct_n1_spec, 11, 3),
    (``path_ind1n, 11, 6), (``path_indn1, 11, 6), (``path_ext, 8, 7)]
  unless projections.length = 28 do throwError "incomplete source projection contract"
  for (name, omitted, explicit) in projections do
    let actual := (outerBinders (← getConstInfo name).type).map (· == .default)
    let expected := List.replicate omitted false ++ List.replicate explicit true
    unless actual == expected do
      throwError "source projection binder mismatch for {name}: {actual} != {expected}"
  for name in [``Destruct1n2PathInd1n, ``Destructn12PathIndn1, ``PathInd1n2Destruct1nPath,
      ``PathIndn12Destructn1Path, ``PathInd1n2Destructn1Path, ``PathIndn12Destruct1nPath] do
    unless Meta.isInstanceCore env name do throwError "missing source instance: {name}"
    unless (env.find? name).any (fun info => match info with | .opaqueInfo _ => true | _ => false) do
      throwError "expected source Qed opacity: {name}"
  for name in [``build_1npath_via_ind1n, ``build_n1path_via_indn1,
      ``build_n1path_via_ind1n, ``build_1npath_via_indn1] do
    unless (env.find? name).any (fun info => match info with | .defnInfo _ => true | _ => false) do
      throwError "expected source Defined transparency: {name}"
  for name in [``GraphLib.vpath_iff_epath_prop,
    ``GraphLib.Path,
    ``GraphLib.EmptyPath,
    ``GraphLib.SinglePath,
    ``GraphLib.ConcatPath,
    ``GraphLib.PathConsView,
    ``GraphLib.path_cons_spec,
    ``GraphLib.Destruct1nPath,
    ``GraphLib.PathSnocView,
    ``GraphLib.path_snoc_spec,
    ``GraphLib.Destructn1Path,
    ``GraphLib.PathInd1n,
    ``GraphLib.PathIndn1,
    ``GraphLib.PathExtensionality,
    ``GraphLib.Some_inversion,
    ``GraphLib.Some_injection,
    ``GraphLib.path_valid_vertex_not_nil,
    ``GraphLib.empty_path_edge,
    ``GraphLib.Destruct1n2PathInd1n,
    ``GraphLib.Destructn12PathIndn1,
    ``GraphLib.build_1npath_via_ind1n,
    ``GraphLib.PathInd1n2Destruct1nPath,
    ``GraphLib.build_n1path_via_indn1,
    ``GraphLib.PathIndn12Destructn1Path,
    ``GraphLib.path_concat_head_elim,
    ``GraphLib.path_concat_tail_elim,
    ``GraphLib.path_concat_assoc,
    ``GraphLib.path_concat_id_l,
    ``GraphLib.path_concat_id_r,
    ``GraphLib.build_n1path_via_ind1n,
    ``GraphLib.PathInd1n2Destructn1Path,
    ``GraphLib.build_1npath_via_indn1,
    ``GraphLib.PathIndn12Destruct1nPath,
    ``GraphLib.vpath_iff_epath_length,
    ``GraphLib.vpath_iff_epath_step,
    ``GraphLib.Build_vpath_iff_epath_prop,
    ``GraphLib.path_valid,
    ``GraphLib.vertex_in_path,
    ``GraphLib.head,
    ``GraphLib.head_valid,
    ``GraphLib.tail,
    ``GraphLib.tail_valid,
    ``GraphLib.edge_in_path,
    ``GraphLib.vpath_iff_epath,
    ``GraphLib.Build_Path,
    ``GraphLib.empty_path,
    ``GraphLib.empty_path_valid,
    ``GraphLib.empty_path_vertex,
    ``GraphLib.Build_EmptyPath,
    ``GraphLib.single_path,
    ``GraphLib.single_path_valid,
    ``GraphLib.single_path_vertex,
    ``GraphLib.single_path_edge,
    ``GraphLib.Build_SinglePath,
    ``GraphLib.concat_path,
    ``GraphLib.concat_path_valid,
    ``GraphLib.concat_path_vertex,
    ``GraphLib.concat_path_edge,
    ``GraphLib.Build_ConcatPath,
    ``GraphLib.DestructBase1n,
    ``GraphLib.DestructStep1n,
    ``GraphLib.DestructBasen1,
    ``GraphLib.DestructStepn1,
    ``GraphLib.destruct_1n_path,
    ``GraphLib.destruct_1n_spec,
    ``GraphLib.Build_Destruct1nPath,
    ``GraphLib.destruct_n1_path,
    ``GraphLib.destruct_n1_spec,
    ``GraphLib.Build_Destructn1Path,
    ``GraphLib.path_ind1n,
    ``GraphLib.Build_PathInd1n,
    ``GraphLib.path_indn1,
    ``GraphLib.Build_PathIndn1,
    ``GraphLib.path_ext,
    ``GraphLib.Build_PathExtensionality] do
    for ax in (← collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

#print axioms GraphLib.Destruct1n2PathInd1n
#print axioms GraphLib.Destructn12PathIndn1
#print axioms GraphLib.PathInd1n2Destruct1nPath
#print axioms GraphLib.PathIndn12Destructn1Path
#print axioms GraphLib.PathInd1n2Destructn1Path
#print axioms GraphLib.PathIndn12Destruct1nPath
#print axioms GraphLib.build_1npath_via_ind1n
#print axioms GraphLib.build_n1path_via_indn1
#print axioms GraphLib.build_n1path_via_ind1n
#print axioms GraphLib.build_1npath_via_indn1
#print axioms GraphLib.path_concat_assoc
