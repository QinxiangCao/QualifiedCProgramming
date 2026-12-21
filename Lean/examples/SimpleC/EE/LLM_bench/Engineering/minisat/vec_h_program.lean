import SimpleC.SL.SeparationLogic

namespace SimpleC.EE.LLM_bench.Engineering.minisat.vec_h_program

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def ProgramLayoutFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type := fun name =>
    if name == "vecp_t" then some 12 else
    if name == "veci_t" then some 12 else
    none
  sizeof_union_type := fun name =>
    none
  sizeof_enum_type := fun name =>
    none
  sizeof_alias_type := fun name =>
    if name == "vecp" then some 12 else
    if name == "veci" then some 12 else
    if name == "vecp_t" then some 12 else
    if name == "veci_t" then some 12 else
    none
  field_type := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "vecp_t" && field == "size" then some (COT_base FET_int) else
      if record == "vecp_t" && field == "cap" then some (COT_base FET_int) else
      if record == "vecp_t" && field == "ptr" then some (COT_base FET_ptr) else
      if record == "veci_t" && field == "size" then some (COT_base FET_int) else
      if record == "veci_t" && field == "cap" then some (COT_base FET_int) else
      if record == "veci_t" && field == "ptr" then some (COT_base FET_ptr) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "vecp" && field == "size" then some (COT_base FET_int) else
      if record == "vecp" && field == "cap" then some (COT_base FET_int) else
      if record == "vecp" && field == "ptr" then some (COT_base FET_ptr) else
      if record == "veci" && field == "size" then some (COT_base FET_int) else
      if record == "veci" && field == "cap" then some (COT_base FET_int) else
      if record == "veci" && field == "ptr" then some (COT_base FET_ptr) else
      if record == "vecp_t" && field == "size" then some (COT_base FET_int) else
      if record == "vecp_t" && field == "cap" then some (COT_base FET_int) else
      if record == "vecp_t" && field == "ptr" then some (COT_base FET_ptr) else
      if record == "veci_t" && field == "size" then some (COT_base FET_int) else
      if record == "veci_t" && field == "cap" then some (COT_base FET_int) else
      if record == "veci_t" && field == "ptr" then some (COT_base FET_ptr) else
      none
    | _ => none
  field_offset := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "vecp_t" && field == "size" then some (0) else
      if record == "vecp_t" && field == "cap" then some (4) else
      if record == "vecp_t" && field == "ptr" then some (8) else
      if record == "veci_t" && field == "size" then some (0) else
      if record == "veci_t" && field == "cap" then some (4) else
      if record == "veci_t" && field == "ptr" then some (8) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "vecp" && field == "size" then some (0) else
      if record == "vecp" && field == "cap" then some (4) else
      if record == "vecp" && field == "ptr" then some (8) else
      if record == "veci" && field == "size" then some (0) else
      if record == "veci" && field == "cap" then some (4) else
      if record == "veci" && field == "ptr" then some (8) else
      if record == "vecp_t" && field == "size" then some (0) else
      if record == "vecp_t" && field == "cap" then some (4) else
      if record == "vecp_t" && field == "ptr" then some (8) else
      if record == "veci_t" && field == "size" then some (0) else
      if record == "veci_t" && field == "cap" then some (4) else
      if record == "veci_t" && field == "ptr" then some (8) else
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

theorem sizeof_struct_vecp_t_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "vecp_t") = some 12 := rfl

theorem field_address_struct_vecp_t_size_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "vecp_t")) "size" = some (base + 0) := rfl

theorem field_type_struct_vecp_t_size_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "vecp_t")) "size" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_vecp_t_size_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "vecp_t")) "size")) = some (base + 0) := rfl

theorem field_address_struct_vecp_t_cap_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "vecp_t")) "cap" = some (base + 4) := rfl

theorem field_type_struct_vecp_t_cap_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "vecp_t")) "cap" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_vecp_t_cap_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "vecp_t")) "cap")) = some (base + 4) := rfl

theorem field_address_struct_vecp_t_ptr_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "vecp_t")) "ptr" = some (base + 8) := rfl

theorem field_type_struct_vecp_t_ptr_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "vecp_t")) "ptr" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_vecp_t_ptr_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "vecp_t")) "ptr")) = some (base + 8) := rfl

theorem sizeof_alias_struct_tag_vecp_t_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "vecp_t") = some 12 := rfl

theorem field_address_alias_struct_tag_vecp_t_size_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "vecp_t")) "size" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_vecp_t_size_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "vecp_t")) "size" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_vecp_t_size_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "vecp_t")) "size")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_vecp_t_cap_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "vecp_t")) "cap" = some (base + 4) := rfl

theorem field_type_alias_struct_tag_vecp_t_cap_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "vecp_t")) "cap" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_vecp_t_cap_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "vecp_t")) "cap")) = some (base + 4) := rfl

theorem field_address_alias_struct_tag_vecp_t_ptr_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "vecp_t")) "ptr" = some (base + 8) := rfl

theorem field_type_alias_struct_tag_vecp_t_ptr_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "vecp_t")) "ptr" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_vecp_t_ptr_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "vecp_t")) "ptr")) = some (base + 8) := rfl

theorem sizeof_struct_veci_t_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "veci_t") = some 12 := rfl

theorem field_address_struct_veci_t_size_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "veci_t")) "size" = some (base + 0) := rfl

theorem field_type_struct_veci_t_size_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "veci_t")) "size" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_veci_t_size_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "veci_t")) "size")) = some (base + 0) := rfl

theorem field_address_struct_veci_t_cap_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "veci_t")) "cap" = some (base + 4) := rfl

theorem field_type_struct_veci_t_cap_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "veci_t")) "cap" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_veci_t_cap_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "veci_t")) "cap")) = some (base + 4) := rfl

theorem field_address_struct_veci_t_ptr_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "veci_t")) "ptr" = some (base + 8) := rfl

theorem field_type_struct_veci_t_ptr_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "veci_t")) "ptr" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_veci_t_ptr_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "veci_t")) "ptr")) = some (base + 8) := rfl

theorem sizeof_alias_struct_tag_veci_t_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "veci_t") = some 12 := rfl

theorem field_address_alias_struct_tag_veci_t_size_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "veci_t")) "size" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_veci_t_size_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "veci_t")) "size" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_veci_t_size_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "veci_t")) "size")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_veci_t_cap_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "veci_t")) "cap" = some (base + 4) := rfl

theorem field_type_alias_struct_tag_veci_t_cap_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "veci_t")) "cap" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_veci_t_cap_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "veci_t")) "cap")) = some (base + 4) := rfl

theorem field_address_alias_struct_tag_veci_t_ptr_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "veci_t")) "ptr" = some (base + 8) := rfl

theorem field_type_alias_struct_tag_veci_t_ptr_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "veci_t")) "ptr" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_veci_t_ptr_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "veci_t")) "ptr")) = some (base + 8) := rfl

theorem sizeof_alias_vecp_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "vecp") = some 12 := rfl

theorem field_address_alias_vecp_size_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "vecp")) "size" = some (base + 0) := rfl

theorem field_type_alias_vecp_size_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "vecp")) "size" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_vecp_size_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "vecp")) "size")) = some (base + 0) := rfl

theorem field_address_alias_vecp_cap_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "vecp")) "cap" = some (base + 4) := rfl

theorem field_type_alias_vecp_cap_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "vecp")) "cap" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_vecp_cap_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "vecp")) "cap")) = some (base + 4) := rfl

theorem field_address_alias_vecp_ptr_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "vecp")) "ptr" = some (base + 8) := rfl

theorem field_type_alias_vecp_ptr_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "vecp")) "ptr" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_vecp_ptr_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "vecp")) "ptr")) = some (base + 8) := rfl

theorem sizeof_alias_veci_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "veci") = some 12 := rfl

theorem field_address_alias_veci_size_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "veci")) "size" = some (base + 0) := rfl

theorem field_type_alias_veci_size_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "veci")) "size" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_veci_size_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "veci")) "size")) = some (base + 0) := rfl

theorem field_address_alias_veci_cap_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "veci")) "cap" = some (base + 4) := rfl

theorem field_type_alias_veci_cap_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "veci")) "cap" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_veci_cap_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "veci")) "cap")) = some (base + 4) := rfl

theorem field_address_alias_veci_ptr_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "veci")) "ptr" = some (base + 8) := rfl

theorem field_type_alias_veci_ptr_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "veci")) "ptr" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_veci_ptr_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "veci")) "ptr")) = some (base + 8) := rfl

-- Actual record data and storage definitions, polymorphic in the C environment and rules.
private noncomputable abbrev recordDerived [SacContext] [SacArchContext] [SacEndianContext] :=
  SimpleC.SL.CommonAssertion.DerivedPredSig.canonical SacContext.arch SacContext.endian SacContext.rules
private noncomputable abbrev recordStores [SacContext] [SacArchContext] [SacEndianContext] :=
  SimpleC.SL.StoreAux.StoreLibSig.canonical SacContext.arch SacContext.endian SacContext.rules recordDerived
private abbrev recordElementCell [SacContext] [SacArchContext] [SacEndianContext] :=
  SimpleC.SL.ArrayLibCore.ArrayLibCoreSig.ELEMENT_CELL
    SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores
private abbrev recordArrayFacade [SacContext] [SacArchContext] [SacEndianContext] :=
  SimpleC.SL.ArrayLib.ArrayLibSig.ArrayFacade
    SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores
private noncomputable abbrev recordUCharArray [SacContext] [SacArchContext] [SacEndianContext] :=
  let derived := SimpleC.SL.CommonAssertion.DerivedPredSig.canonical
    SacContext.arch SacContext.endian SacContext.rules
  let stores := SimpleC.SL.StoreAux.StoreLibSig.canonical
    SacContext.arch SacContext.endian SacContext.rules derived
  SimpleC.SL.ArrayLib.UCharArray SacContext.arch SacContext.endian SacContext.rules derived stores

private theorem recordUCharArray_to_align [SacContext] [SacArchContext] [SacEndianContext]
    (x n : Int) : recordUCharArray.undef_full x n |--
    SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules n := by
  simpa only [Int.mul_one] using recordUCharArray.undef_full_to_align x n

private theorem recordUCharArray_merge [SacContext] [SacArchContext] [SacEndianContext]
    (x n m : Int) (hn : 0 <= n) (hm : 0 <= m) :
    recordUCharArray.undef_full x n ** recordUCharArray.undef_full (x + n) m |--
    recordUCharArray.undef_full x (n + m) := by
  simpa only [Int.mul_one, show n + m - n = m by omega] using
    recordUCharArray.undef_full_merge_to_undef_full x n (n + m) (by omega)

private theorem recordUCharArray_split [SacContext] [SacArchContext] [SacEndianContext]
    (x n m : Int) (hn : 0 <= n) (hm : 0 <= m) :
    recordUCharArray.undef_full x (n + m) |--
    recordUCharArray.undef_full x n ** recordUCharArray.undef_full (x + n) m := by
  simpa only [Int.mul_one, show n + m - n = m by omega] using
    recordUCharArray.undef_full_split_to_undef_full x n (n + m) (by omega)

-- Only address facts used by byte coverage; no sizeof or architecture is fixed.
-- Keep layout classes separate from data types such as RecordFooLayout.
class CRecordLayouts.Recordvecp_t [CEnv] [SacArchContext] : Prop where
  lookup_vecp_t_size : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "size")) = some (x + 0)
  lookup_vecp_t_cap : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "cap")) = some (x + 4)
  lookup_vecp_t_ptr : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "ptr")) = some (x + 8)

theorem CRecordLayouts.Recordvecp_t.addr_vecp_t_size [CEnv] [SacArchContext] [CRecordLayouts.Recordvecp_t] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "size")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.Recordvecp_t.lookup_vecp_t_size x)

theorem CRecordLayouts.Recordvecp_t.addr_vecp_t_cap [CEnv] [SacArchContext] [CRecordLayouts.Recordvecp_t] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "cap")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.Recordvecp_t.lookup_vecp_t_cap x)

theorem CRecordLayouts.Recordvecp_t.addr_vecp_t_ptr [CEnv] [SacArchContext] [CRecordLayouts.Recordvecp_t] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "ptr")) = x + 8 := eval_arrow_const_of_lookup (CRecordLayouts.Recordvecp_t.lookup_vecp_t_ptr x)

instance programRecordvecp_tLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.Recordvecp_t := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_vecp_t_size := fun x => rfl
    lookup_vecp_t_cap := fun x => rfl
    lookup_vecp_t_ptr := fun x => rfl
  }

structure Recordvecp_t where
  make_record_vecp_t ::
  vecp_t_size : Int
  vecp_t_cap : Int
  vecp_t_ptr : Int

export Recordvecp_t (make_record_vecp_t vecp_t_size vecp_t_cap vecp_t_ptr)

def zero_record_vecp_t : Recordvecp_t :=
  make_record_vecp_t (0) (0) (0)

instance : Inhabited Recordvecp_t := ⟨zero_record_vecp_t⟩


noncomputable def StructPaddingvecp_t [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  emp

noncomputable def StructPredvecp_t [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordvecp_t) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "size"))) # INT |-> (vecp_t_size v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "cap"))) # INT |-> (vecp_t_cap v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "ptr"))) # PTR |-> (vecp_t_ptr v)) **
  (StructPaddingvecp_t x)

noncomputable def UndefStructPredvecp_t [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "size"))) # INT |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "cap"))) # INT |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "ptr"))) # PTR |->_) **
  (StructPaddingvecp_t x)

def update_record_vecp_t_size (v : Recordvecp_t) (new_value : Int) : Recordvecp_t :=
  make_record_vecp_t new_value (vecp_t_cap v) (vecp_t_ptr v)

noncomputable def StructPredvecp_t_remainder_size [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordvecp_t) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "cap"))) # INT |-> (vecp_t_cap v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "ptr"))) # PTR |-> (vecp_t_ptr v)) **
  (StructPaddingvecp_t x)

def update_record_vecp_t_cap (v : Recordvecp_t) (new_value : Int) : Recordvecp_t :=
  make_record_vecp_t (vecp_t_size v) new_value (vecp_t_ptr v)

noncomputable def StructPredvecp_t_remainder_cap [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordvecp_t) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "size"))) # INT |-> (vecp_t_size v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "ptr"))) # PTR |-> (vecp_t_ptr v)) **
  (StructPaddingvecp_t x)

def update_record_vecp_t_ptr (v : Recordvecp_t) (new_value : Int) : Recordvecp_t :=
  make_record_vecp_t (vecp_t_size v) (vecp_t_cap v) new_value

noncomputable def StructPredvecp_t_remainder_ptr [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordvecp_t) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "size"))) # INT |-> (vecp_t_size v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "cap"))) # INT |-> (vecp_t_cap v)) **
  (StructPaddingvecp_t x)

theorem store_Predvecp_t_to_undef [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordvecp_t) :
    StructPredvecp_t x v |-- UndefStructPredvecp_t x := by
  unfold StructPredvecp_t UndefStructPredvecp_t
  apply SacContext.rules.toContext.derivable1_sepcon_mono
  ·
    apply SacContext.rules.toContext.derivable1_sepcon_mono
    ·
      apply SacContext.rules.toContext.derivable1_sepcon_mono
      ·
        exact (SimpleC.SL.StoreAux.StoreLibSig.store_int_undef_store_int (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "size"))) (vecp_t_size v))
      · exact (SimpleC.SL.StoreAux.StoreLibSig.store_int_undef_store_int (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "cap"))) (vecp_t_cap v))
    · exact (SimpleC.SL.StoreAux.StoreLibSig.store_ptr_undef_store_ptr (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "ptr"))) (vecp_t_ptr v))
  · cancel

theorem StructPaddingvecp_t_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) :
    StructPaddingvecp_t x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0 := by
  unfold StructPaddingvecp_t
  exact emp_to_store_align_zero

theorem undefstore_Predvecp_t_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) :
    UndefStructPredvecp_t x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 := by
  unfold UndefStructPredvecp_t
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "size"))) # INT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_int_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "size"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "cap"))) # INT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_int_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "cap"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 4 4
  sep_apply merge_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "ptr"))) # PTR |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    simpa only [hptr] using (SimpleC.SL.StoreAux.StoreLibSig.undef_store_ptr_align (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "ptr"))))
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 8 4
  sep_apply merge_count
  sep_apply (StructPaddingvecp_t_to_align x)
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 12 0
  sep_apply merge_count
  cancel

theorem store_Predvecp_t_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) (v : Recordvecp_t) :
    StructPredvecp_t x v |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 := by
  sep_apply (store_Predvecp_t_to_undef x v)
  exact undefstore_Predvecp_t_to_align hptr x

noncomputable def StoreStructvecp_tAsElement [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) : recordElementCell where
  A := Recordvecp_t
  sizeA := 12
  cell := StructPredvecp_t
  undef_cell := UndefStructPredvecp_t
  cell_to_undef := store_Predvecp_t_to_undef
  cell_to_align := store_Predvecp_t_to_align hptr
  undef_cell_to_align := undefstore_Predvecp_t_to_align hptr

theorem StoreStructvecp_tAsElement_sizeA_eq [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) :
    (StoreStructvecp_tAsElement hptr ).sizeA = 12 := rfl

noncomputable def Structvecp_tArray [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) : recordArrayFacade :=
  ⟨StoreStructvecp_tAsElement hptr ⟩

theorem undefstore_Predvecp_t_to_uchar_full [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordvecp_t] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) :
    UndefStructPredvecp_t x |-- recordUCharArray.undef_full x 12 := by
  unfold UndefStructPredvecp_t StructPaddingvecp_t
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "size"))) # INT |->_) |-- recordUCharArray.undef_full (x + 0) 4 := by
    rw [CRecordLayouts.Recordvecp_t.addr_vecp_t_size]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_int_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "cap"))) # INT |->_) |-- recordUCharArray.undef_full (x + 4) 4 := by
    rw [CRecordLayouts.Recordvecp_t.addr_vecp_t_cap]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_int_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "ptr"))) # PTR |->_) |-- recordUCharArray.undef_full (x + 8) 4 := by
    rw [CRecordLayouts.Recordvecp_t.addr_vecp_t_ptr]
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_ptr_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 8)
  sep_apply field_bytes
  have merge_bytes : recordUCharArray.undef_full (x + 0) 4 **
      recordUCharArray.undef_full (x + 4) 4 |--
      recordUCharArray.undef_full (x + 0) 8 := by
    simpa only [Int.add_zero] using
      recordUCharArray_merge x 4 4 (by decide) (by decide)
  sep_apply merge_bytes
  have merge_bytes : recordUCharArray.undef_full (x + 0) 8 **
      recordUCharArray.undef_full (x + 8) 4 |--
      recordUCharArray.undef_full (x + 0) 12 := by
    simpa only [Int.add_zero] using
      recordUCharArray_merge x 8 4 (by decide) (by decide)
  sep_apply merge_bytes
  simp only [Int.add_zero]
  cancel

theorem uchar_full_to_undefstore_Predvecp_t [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordvecp_t] (hptr : SacContext.arch.ptr_size_Z = 4) (hptrAlign : SacContext.arch.ptr_align = 4) (x : Int) (hx : SacContext.arch.aligned 4 x) :
    recordUCharArray.undef_full x 12 |-- UndefStructPredvecp_t x := by
  unfold UndefStructPredvecp_t StructPaddingvecp_t
  have start_bytes : recordUCharArray.undef_full x 12 |--
      recordUCharArray.undef_full (x + 0) 12 := by
    simp only [Int.add_zero]
    cancel
  sep_apply start_bytes
  have split_bytes : recordUCharArray.undef_full (x + 0) 12 |--
      recordUCharArray.undef_full (x + 0) 4 **
      recordUCharArray.undef_full (x + 4) 8 := by
    simpa only [Int.add_assoc] using
      recordUCharArray_split (x + 0) 4 8 (by decide) (by decide)
  sep_apply split_bytes
  have field_align : SacContext.arch.aligned 4 (x + 0) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 0 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 0) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "size"))) # INT |->_) := by
    rw [CRecordLayouts.Recordvecp_t.addr_vecp_t_size]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_int
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0) field_align
  sep_apply field_store
  have split_bytes : recordUCharArray.undef_full (x + 4) 8 |--
      recordUCharArray.undef_full (x + 4) 4 **
      recordUCharArray.undef_full (x + 8) 4 := by
    simpa only [Int.add_assoc] using
      recordUCharArray_split (x + 4) 4 4 (by decide) (by decide)
  sep_apply split_bytes
  have field_align : SacContext.arch.aligned 4 (x + 4) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 4 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 4) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "cap"))) # INT |->_) := by
    rw [CRecordLayouts.Recordvecp_t.addr_vecp_t_cap]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_int
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4) field_align
  sep_apply field_store
  have field_align : SacContext.arch.aligned 4 (x + 8) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 8 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 8) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "vecp_t")) "ptr"))) # PTR |->_) := by
    rw [CRecordLayouts.Recordvecp_t.addr_vecp_t_ptr]
    have ptr_align : SacContext.arch.aligned SacContext.arch.ptr_align (x + 8) := by
      simpa only [hptrAlign] using field_align
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_ptr
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 8) ptr_align
  sep_apply field_store
  cancel

-- Only address facts used by byte coverage; no sizeof or architecture is fixed.
-- Keep layout classes separate from data types such as RecordFooLayout.
class CRecordLayouts.Recordveci_t [CEnv] [SacArchContext] : Prop where
  lookup_veci_t_size : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "size")) = some (x + 0)
  lookup_veci_t_cap : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "cap")) = some (x + 4)
  lookup_veci_t_ptr : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "ptr")) = some (x + 8)

theorem CRecordLayouts.Recordveci_t.addr_veci_t_size [CEnv] [SacArchContext] [CRecordLayouts.Recordveci_t] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "size")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.Recordveci_t.lookup_veci_t_size x)

theorem CRecordLayouts.Recordveci_t.addr_veci_t_cap [CEnv] [SacArchContext] [CRecordLayouts.Recordveci_t] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "cap")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.Recordveci_t.lookup_veci_t_cap x)

theorem CRecordLayouts.Recordveci_t.addr_veci_t_ptr [CEnv] [SacArchContext] [CRecordLayouts.Recordveci_t] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "ptr")) = x + 8 := eval_arrow_const_of_lookup (CRecordLayouts.Recordveci_t.lookup_veci_t_ptr x)

instance programRecordveci_tLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.Recordveci_t := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_veci_t_size := fun x => rfl
    lookup_veci_t_cap := fun x => rfl
    lookup_veci_t_ptr := fun x => rfl
  }

structure Recordveci_t where
  make_record_veci_t ::
  veci_t_size : Int
  veci_t_cap : Int
  veci_t_ptr : Int

export Recordveci_t (make_record_veci_t veci_t_size veci_t_cap veci_t_ptr)

def zero_record_veci_t : Recordveci_t :=
  make_record_veci_t (0) (0) (0)

instance : Inhabited Recordveci_t := ⟨zero_record_veci_t⟩


noncomputable def StructPaddingveci_t [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  emp

noncomputable def StructPredveci_t [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordveci_t) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "size"))) # INT |-> (veci_t_size v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "cap"))) # INT |-> (veci_t_cap v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "ptr"))) # PTR |-> (veci_t_ptr v)) **
  (StructPaddingveci_t x)

noncomputable def UndefStructPredveci_t [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "size"))) # INT |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "cap"))) # INT |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "ptr"))) # PTR |->_) **
  (StructPaddingveci_t x)

def update_record_veci_t_size (v : Recordveci_t) (new_value : Int) : Recordveci_t :=
  make_record_veci_t new_value (veci_t_cap v) (veci_t_ptr v)

noncomputable def StructPredveci_t_remainder_size [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordveci_t) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "cap"))) # INT |-> (veci_t_cap v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "ptr"))) # PTR |-> (veci_t_ptr v)) **
  (StructPaddingveci_t x)

def update_record_veci_t_cap (v : Recordveci_t) (new_value : Int) : Recordveci_t :=
  make_record_veci_t (veci_t_size v) new_value (veci_t_ptr v)

noncomputable def StructPredveci_t_remainder_cap [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordveci_t) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "size"))) # INT |-> (veci_t_size v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "ptr"))) # PTR |-> (veci_t_ptr v)) **
  (StructPaddingveci_t x)

def update_record_veci_t_ptr (v : Recordveci_t) (new_value : Int) : Recordveci_t :=
  make_record_veci_t (veci_t_size v) (veci_t_cap v) new_value

noncomputable def StructPredveci_t_remainder_ptr [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordveci_t) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "size"))) # INT |-> (veci_t_size v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "cap"))) # INT |-> (veci_t_cap v)) **
  (StructPaddingveci_t x)

theorem store_Predveci_t_to_undef [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordveci_t) :
    StructPredveci_t x v |-- UndefStructPredveci_t x := by
  unfold StructPredveci_t UndefStructPredveci_t
  apply SacContext.rules.toContext.derivable1_sepcon_mono
  ·
    apply SacContext.rules.toContext.derivable1_sepcon_mono
    ·
      apply SacContext.rules.toContext.derivable1_sepcon_mono
      ·
        exact (SimpleC.SL.StoreAux.StoreLibSig.store_int_undef_store_int (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "size"))) (veci_t_size v))
      · exact (SimpleC.SL.StoreAux.StoreLibSig.store_int_undef_store_int (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "cap"))) (veci_t_cap v))
    · exact (SimpleC.SL.StoreAux.StoreLibSig.store_ptr_undef_store_ptr (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "ptr"))) (veci_t_ptr v))
  · cancel

theorem StructPaddingveci_t_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) :
    StructPaddingveci_t x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0 := by
  unfold StructPaddingveci_t
  exact emp_to_store_align_zero

theorem undefstore_Predveci_t_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) :
    UndefStructPredveci_t x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 := by
  unfold UndefStructPredveci_t
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "size"))) # INT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_int_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "size"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "cap"))) # INT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_int_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "cap"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 4 4
  sep_apply merge_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "ptr"))) # PTR |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    simpa only [hptr] using (SimpleC.SL.StoreAux.StoreLibSig.undef_store_ptr_align (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "ptr"))))
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 8 4
  sep_apply merge_count
  sep_apply (StructPaddingveci_t_to_align x)
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 12 0
  sep_apply merge_count
  cancel

theorem store_Predveci_t_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) (v : Recordveci_t) :
    StructPredveci_t x v |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 := by
  sep_apply (store_Predveci_t_to_undef x v)
  exact undefstore_Predveci_t_to_align hptr x

noncomputable def StoreStructveci_tAsElement [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) : recordElementCell where
  A := Recordveci_t
  sizeA := 12
  cell := StructPredveci_t
  undef_cell := UndefStructPredveci_t
  cell_to_undef := store_Predveci_t_to_undef
  cell_to_align := store_Predveci_t_to_align hptr
  undef_cell_to_align := undefstore_Predveci_t_to_align hptr

theorem StoreStructveci_tAsElement_sizeA_eq [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) :
    (StoreStructveci_tAsElement hptr ).sizeA = 12 := rfl

noncomputable def Structveci_tArray [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) : recordArrayFacade :=
  ⟨StoreStructveci_tAsElement hptr ⟩

theorem undefstore_Predveci_t_to_uchar_full [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordveci_t] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) :
    UndefStructPredveci_t x |-- recordUCharArray.undef_full x 12 := by
  unfold UndefStructPredveci_t StructPaddingveci_t
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "size"))) # INT |->_) |-- recordUCharArray.undef_full (x + 0) 4 := by
    rw [CRecordLayouts.Recordveci_t.addr_veci_t_size]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_int_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "cap"))) # INT |->_) |-- recordUCharArray.undef_full (x + 4) 4 := by
    rw [CRecordLayouts.Recordveci_t.addr_veci_t_cap]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_int_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "ptr"))) # PTR |->_) |-- recordUCharArray.undef_full (x + 8) 4 := by
    rw [CRecordLayouts.Recordveci_t.addr_veci_t_ptr]
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_ptr_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 8)
  sep_apply field_bytes
  have merge_bytes : recordUCharArray.undef_full (x + 0) 4 **
      recordUCharArray.undef_full (x + 4) 4 |--
      recordUCharArray.undef_full (x + 0) 8 := by
    simpa only [Int.add_zero] using
      recordUCharArray_merge x 4 4 (by decide) (by decide)
  sep_apply merge_bytes
  have merge_bytes : recordUCharArray.undef_full (x + 0) 8 **
      recordUCharArray.undef_full (x + 8) 4 |--
      recordUCharArray.undef_full (x + 0) 12 := by
    simpa only [Int.add_zero] using
      recordUCharArray_merge x 8 4 (by decide) (by decide)
  sep_apply merge_bytes
  simp only [Int.add_zero]
  cancel

theorem uchar_full_to_undefstore_Predveci_t [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordveci_t] (hptr : SacContext.arch.ptr_size_Z = 4) (hptrAlign : SacContext.arch.ptr_align = 4) (x : Int) (hx : SacContext.arch.aligned 4 x) :
    recordUCharArray.undef_full x 12 |-- UndefStructPredveci_t x := by
  unfold UndefStructPredveci_t StructPaddingveci_t
  have start_bytes : recordUCharArray.undef_full x 12 |--
      recordUCharArray.undef_full (x + 0) 12 := by
    simp only [Int.add_zero]
    cancel
  sep_apply start_bytes
  have split_bytes : recordUCharArray.undef_full (x + 0) 12 |--
      recordUCharArray.undef_full (x + 0) 4 **
      recordUCharArray.undef_full (x + 4) 8 := by
    simpa only [Int.add_assoc] using
      recordUCharArray_split (x + 0) 4 8 (by decide) (by decide)
  sep_apply split_bytes
  have field_align : SacContext.arch.aligned 4 (x + 0) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 0 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 0) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "size"))) # INT |->_) := by
    rw [CRecordLayouts.Recordveci_t.addr_veci_t_size]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_int
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0) field_align
  sep_apply field_store
  have split_bytes : recordUCharArray.undef_full (x + 4) 8 |--
      recordUCharArray.undef_full (x + 4) 4 **
      recordUCharArray.undef_full (x + 8) 4 := by
    simpa only [Int.add_assoc] using
      recordUCharArray_split (x + 4) 4 4 (by decide) (by decide)
  sep_apply split_bytes
  have field_align : SacContext.arch.aligned 4 (x + 4) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 4 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 4) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "cap"))) # INT |->_) := by
    rw [CRecordLayouts.Recordveci_t.addr_veci_t_cap]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_int
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4) field_align
  sep_apply field_store
  have field_align : SacContext.arch.aligned 4 (x + 8) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 8 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 8) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "veci_t")) "ptr"))) # PTR |->_) := by
    rw [CRecordLayouts.Recordveci_t.addr_veci_t_ptr]
    have ptr_align : SacContext.arch.aligned SacContext.arch.ptr_align (x + 8) := by
      simpa only [hptrAlign] using field_align
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_ptr
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 8) ptr_align
  sep_apply field_store
  cancel

end SimpleC.EE.LLM_bench.Engineering.minisat.vec_h_program
