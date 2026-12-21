import SimpleC.SL.SeparationLogic

import SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program
namespace SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

open SimpleC.EE.LLM_bench.Algorithms.Kruskal.union_find_def_h_program
def ProgramLayoutFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type := fun name =>
    if name == "mst_tree" then some 12 else
    none
  sizeof_union_type := fun name =>
    none
  sizeof_enum_type := fun name =>
    none
  sizeof_alias_type := fun name =>
    if name == "__uint128_t" then some 16 else
    if name == "__int128_t" then some 16 else
    if name == "mst_tree" then some 12 else
    none
  field_type := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "mst_tree" && field == "ru" then some (COT_base FET_ptr) else
      if record == "mst_tree" && field == "rv" then some (COT_base FET_ptr) else
      if record == "mst_tree" && field == "rw" then some (COT_base FET_ptr) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "mst_tree" && field == "ru" then some (COT_base FET_ptr) else
      if record == "mst_tree" && field == "rv" then some (COT_base FET_ptr) else
      if record == "mst_tree" && field == "rw" then some (COT_base FET_ptr) else
      none
    | _ => none
  field_offset := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "mst_tree" && field == "ru" then some (0) else
      if record == "mst_tree" && field == "rv" then some (4) else
      if record == "mst_tree" && field == "rw" then some (8) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "mst_tree" && field == "ru" then some (0) else
      if record == "mst_tree" && field == "rv" then some (4) else
      if record == "mst_tree" && field == "rw" then some (8) else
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

theorem sizeof_struct_mst_tree_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "mst_tree") = some 12 := rfl

theorem field_address_struct_mst_tree_ru_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "mst_tree")) "ru" = some (base + 0) := rfl

theorem field_type_struct_mst_tree_ru_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "mst_tree")) "ru" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_mst_tree_ru_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "mst_tree")) "ru")) = some (base + 0) := rfl

theorem field_address_struct_mst_tree_rv_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "mst_tree")) "rv" = some (base + 4) := rfl

theorem field_type_struct_mst_tree_rv_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "mst_tree")) "rv" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_mst_tree_rv_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "mst_tree")) "rv")) = some (base + 4) := rfl

theorem field_address_struct_mst_tree_rw_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "mst_tree")) "rw" = some (base + 8) := rfl

theorem field_type_struct_mst_tree_rw_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "mst_tree")) "rw" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_mst_tree_rw_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "mst_tree")) "rw")) = some (base + 8) := rfl

theorem sizeof_alias_struct_tag_mst_tree_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "mst_tree") = some 12 := rfl

theorem field_address_alias_struct_tag_mst_tree_ru_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "mst_tree")) "ru" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_mst_tree_ru_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "mst_tree")) "ru" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_mst_tree_ru_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "mst_tree")) "ru")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_mst_tree_rv_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "mst_tree")) "rv" = some (base + 4) := rfl

theorem field_type_alias_struct_tag_mst_tree_rv_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "mst_tree")) "rv" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_mst_tree_rv_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "mst_tree")) "rv")) = some (base + 4) := rfl

theorem field_address_alias_struct_tag_mst_tree_rw_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "mst_tree")) "rw" = some (base + 8) := rfl

theorem field_type_alias_struct_tag_mst_tree_rw_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "mst_tree")) "rw" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_mst_tree_rw_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "mst_tree")) "rw")) = some (base + 8) := rfl

theorem sizeof_alias___uint128_t_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "__uint128_t") = some 16 := rfl

theorem sizeof_alias___int128_t_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "__int128_t") = some 16 := rfl

-- Only address facts used by byte coverage; no sizeof or architecture is fixed.
-- Keep layout classes separate from data types such as RecordFooLayout.
class CRecordLayouts.Recordmst_tree [CEnv] [SacArchContext] : Prop where
  lookup_mst_tree_ru : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "mst_tree")) "ru")) = some (x + 0)
  lookup_mst_tree_rv : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "mst_tree")) "rv")) = some (x + 4)
  lookup_mst_tree_rw : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "mst_tree")) "rw")) = some (x + 8)

theorem CRecordLayouts.Recordmst_tree.addr_mst_tree_ru [CEnv] [SacArchContext] [CRecordLayouts.Recordmst_tree] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "mst_tree")) "ru")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.Recordmst_tree.lookup_mst_tree_ru x)

theorem CRecordLayouts.Recordmst_tree.addr_mst_tree_rv [CEnv] [SacArchContext] [CRecordLayouts.Recordmst_tree] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "mst_tree")) "rv")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.Recordmst_tree.lookup_mst_tree_rv x)

theorem CRecordLayouts.Recordmst_tree.addr_mst_tree_rw [CEnv] [SacArchContext] [CRecordLayouts.Recordmst_tree] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "mst_tree")) "rw")) = x + 8 := eval_arrow_const_of_lookup (CRecordLayouts.Recordmst_tree.lookup_mst_tree_rw x)

instance programRecordmst_treeLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.Recordmst_tree := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_mst_tree_ru := fun x => rfl
    lookup_mst_tree_rv := fun x => rfl
    lookup_mst_tree_rw := fun x => rfl
  }

end SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_c_program
