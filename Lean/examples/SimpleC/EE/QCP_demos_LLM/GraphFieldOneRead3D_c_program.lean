import SimpleC.SL.SeparationLogic

namespace SimpleC.EE.QCP_demos_LLM.GraphFieldOneRead3D_c_program

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def ProgramLayoutFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type := fun name =>
    if name == "GraphBox" then some 96 else
    none
  sizeof_union_type := fun name =>
    none
  sizeof_enum_type := fun name =>
    none
  sizeof_alias_type := fun name =>
    if name == "__uint128_t" then some 16 else
    if name == "__int128_t" then some 16 else
    if name == "GraphBox" then some 96 else
    none
  field_type := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "GraphBox" && field == "graph" then some (COT_array (COT_array (COT_array (COT_base FET_int) 4) 3) 2) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "GraphBox" && field == "graph" then some (COT_array (COT_array (COT_array (COT_base FET_int) 4) 3) 2) else
      none
    | _ => none
  field_offset := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "GraphBox" && field == "graph" then some (0) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "GraphBox" && field == "graph" then some (0) else
      none
    | _ => none

private abbrev programABI : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩

def ProgramCEnv (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) : CEnv where
  cenv_ptr_size := 4
  sizeof_struct_type? := sizeof_layout_lookup ProgramLayoutFragment.sizeof_struct_type
  sizeof_union_type? := sizeof_layout_lookup ProgramLayoutFragment.sizeof_union_type
  sizeof_enum_type? := sizeof_layout_lookup ProgramLayoutFragment.sizeof_enum_type
  sizeof_alias_type? := sizeof_layout_lookup ProgramLayoutFragment.sizeof_alias_type
  variable_address := fun x => max 1 (program_variable_address x)
  variable_type := program_variable_type
  field_type? := field_type_lookup ProgramLayoutFragment.field_type
  field_address? := field_address_lookup ProgramLayoutFragment.field_offset

theorem addr_of_LE_var_not_zero (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (x : String) :
    @eval_addr_expr (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_var x)) ≠ 0 := by
  change max 1 (program_variable_address x) ≠ (0 : Int)
  intro hz
  have h : (1 : Int) ≤ max 1 (program_variable_address x) := Int.le_max_left _ _
  rw [hz] at h
  exact absurd h (by decide)

theorem sizeof_struct_GraphBox_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "GraphBox") = some 96 := rfl

theorem field_address_struct_GraphBox_graph_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "GraphBox")) "graph" = some (base + 0) := rfl

theorem field_type_struct_GraphBox_graph_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "GraphBox")) "graph" = some (COT_array (COT_array (COT_array (COT_base FET_int) 4) 3) 2) := rfl

theorem eval_addr_expr_struct_GraphBox_graph_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "GraphBox")) "graph")) = some (base + 0) := rfl

theorem sizeof_alias_struct_tag_GraphBox_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "GraphBox") = some 96 := rfl

theorem field_address_alias_struct_tag_GraphBox_graph_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "GraphBox")) "graph" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_GraphBox_graph_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "GraphBox")) "graph" = some (COT_array (COT_array (COT_array (COT_base FET_int) 4) 3) 2) := rfl

theorem eval_addr_expr_alias_struct_tag_GraphBox_graph_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "GraphBox")) "graph")) = some (base + 0) := rfl

theorem sizeof_alias___uint128_t_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "__uint128_t") = some 16 := rfl

theorem sizeof_alias___int128_t_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "__int128_t") = some 16 := rfl

-- Only address facts used by byte coverage; no sizeof or architecture is fixed.
-- Keep layout classes separate from data types such as RecordFooLayout.
class CRecordLayouts.RecordGraphBox [CEnv] [SacArchContext] : Prop where
  lookup_GraphBox_graph : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "GraphBox")) "graph")) = some (x + 0)

theorem CRecordLayouts.RecordGraphBox.addr_GraphBox_graph [CEnv] [SacArchContext] [CRecordLayouts.RecordGraphBox] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "GraphBox")) "graph")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.RecordGraphBox.lookup_GraphBox_graph x)

instance programRecordGraphBoxLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.RecordGraphBox := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_GraphBox_graph := fun x => rfl
  }

end SimpleC.EE.QCP_demos_LLM.GraphFieldOneRead3D_c_program
