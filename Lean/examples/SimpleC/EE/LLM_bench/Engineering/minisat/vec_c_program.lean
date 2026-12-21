import SimpleC.SL.SeparationLogic

import SimpleC.EE.LLM_bench.Engineering.minisat.vec_h_program
namespace SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

open SimpleC.EE.LLM_bench.Engineering.minisat.vec_h_program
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
    if name == "__uint128_t" then some 16 else
    if name == "__int128_t" then some 16 else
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

theorem sizeof_alias___uint128_t_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "__uint128_t") = some 16 := rfl

theorem sizeof_alias___int128_t_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "__int128_t") = some 16 := rfl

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


instance programRecordvecp_tLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    SimpleC.EE.LLM_bench.Engineering.minisat.vec_h_program.CRecordLayouts.Recordvecp_t := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_vecp_t_size := fun x => rfl
    lookup_vecp_t_cap := fun x => rfl
    lookup_vecp_t_ptr := fun x => rfl
  }


instance programRecordveci_tLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    SimpleC.EE.LLM_bench.Engineering.minisat.vec_h_program.CRecordLayouts.Recordveci_t := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_veci_t_size := fun x => rfl
    lookup_veci_t_cap := fun x => rfl
    lookup_veci_t_ptr := fun x => rfl
  }

end SimpleC.EE.LLM_bench.Engineering.minisat.vec_c_program
