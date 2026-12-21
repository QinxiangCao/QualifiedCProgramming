import SimpleC.SL.SeparationLogic

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def ProgramLayoutFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type := fun name =>
    if name == "anonymous P087_1513F_swapping_problem struct 1" then some 8 else
    none
  sizeof_union_type := fun name =>
    none
  sizeof_enum_type := fun name =>
    none
  sizeof_alias_type := fun name =>
    if name == "Seg" then some 8 else
    if name == "i64" then some 8 else
    if name == "__uint128_t" then some 16 else
    if name == "__int128_t" then some 16 else
    none
  field_type := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "anonymous P087_1513F_swapping_problem struct 1" && field == "l" then some (COT_base FET_int) else
      if record == "anonymous P087_1513F_swapping_problem struct 1" && field == "r" then some (COT_base FET_int) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "Seg" && field == "l" then some (COT_base FET_int) else
      if record == "Seg" && field == "r" then some (COT_base FET_int) else
      if record == "anonymous P087_1513F_swapping_problem struct 1" && field == "l" then some (COT_base FET_int) else
      if record == "anonymous P087_1513F_swapping_problem struct 1" && field == "r" then some (COT_base FET_int) else
      none
    | _ => none
  field_offset := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "anonymous P087_1513F_swapping_problem struct 1" && field == "l" then some (0) else
      if record == "anonymous P087_1513F_swapping_problem struct 1" && field == "r" then some (4) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "Seg" && field == "l" then some (0) else
      if record == "Seg" && field == "r" then some (4) else
      if record == "anonymous P087_1513F_swapping_problem struct 1" && field == "l" then some (0) else
      if record == "anonymous P087_1513F_swapping_problem struct 1" && field == "r" then some (4) else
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

theorem sizeof_struct_anonymous_P087_1513F_swapping_problem_struct_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "anonymous P087_1513F_swapping_problem struct 1") = some 8 := rfl

theorem field_address_struct_anonymous_P087_1513F_swapping_problem_struct_1_l_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "anonymous P087_1513F_swapping_problem struct 1")) "l" = some (base + 0) := rfl

theorem field_type_struct_anonymous_P087_1513F_swapping_problem_struct_1_l_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "anonymous P087_1513F_swapping_problem struct 1")) "l" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_anonymous_P087_1513F_swapping_problem_struct_1_l_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "anonymous P087_1513F_swapping_problem struct 1")) "l")) = some (base + 0) := rfl

theorem field_address_struct_anonymous_P087_1513F_swapping_problem_struct_1_r_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "anonymous P087_1513F_swapping_problem struct 1")) "r" = some (base + 4) := rfl

theorem field_type_struct_anonymous_P087_1513F_swapping_problem_struct_1_r_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "anonymous P087_1513F_swapping_problem struct 1")) "r" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_anonymous_P087_1513F_swapping_problem_struct_1_r_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "anonymous P087_1513F_swapping_problem struct 1")) "r")) = some (base + 4) := rfl

theorem field_address_alias_struct_tag_anonymous_P087_1513F_swapping_problem_struct_1_l_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous P087_1513F_swapping_problem struct 1")) "l" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_anonymous_P087_1513F_swapping_problem_struct_1_l_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous P087_1513F_swapping_problem struct 1")) "l" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_anonymous_P087_1513F_swapping_problem_struct_1_l_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous P087_1513F_swapping_problem struct 1")) "l")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_anonymous_P087_1513F_swapping_problem_struct_1_r_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous P087_1513F_swapping_problem struct 1")) "r" = some (base + 4) := rfl

theorem field_type_alias_struct_tag_anonymous_P087_1513F_swapping_problem_struct_1_r_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous P087_1513F_swapping_problem struct 1")) "r" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_anonymous_P087_1513F_swapping_problem_struct_1_r_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous P087_1513F_swapping_problem struct 1")) "r")) = some (base + 4) := rfl

theorem sizeof_alias_Seg_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "Seg") = some 8 := rfl

theorem field_address_alias_Seg_l_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "Seg")) "l" = some (base + 0) := rfl

theorem field_type_alias_Seg_l_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "Seg")) "l" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_Seg_l_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "Seg")) "l")) = some (base + 0) := rfl

theorem field_address_alias_Seg_r_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "Seg")) "r" = some (base + 4) := rfl

theorem field_type_alias_Seg_r_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "Seg")) "r" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_Seg_r_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "Seg")) "r")) = some (base + 4) := rfl

theorem sizeof_alias_i64_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "i64") = some 8 := rfl

theorem sizeof_alias___uint128_t_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "__uint128_t") = some 16 := rfl

theorem sizeof_alias___int128_t_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "__int128_t") = some 16 := rfl

-- Only address facts used by byte coverage; no sizeof or architecture is fixed.
-- Keep layout classes separate from data types such as RecordFooLayout.
class CRecordLayouts.RecordAnonymous_P087_1513F_swapping_problem_S1 [CEnv] [SacArchContext] : Prop where
  lookup_Anonymous_P087_1513F_swapping_problem_S1_l : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous P087_1513F_swapping_problem struct 1")) "l")) = some (x + 0)
  lookup_Anonymous_P087_1513F_swapping_problem_S1_r : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous P087_1513F_swapping_problem struct 1")) "r")) = some (x + 4)

theorem CRecordLayouts.RecordAnonymous_P087_1513F_swapping_problem_S1.addr_Anonymous_P087_1513F_swapping_problem_S1_l [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_P087_1513F_swapping_problem_S1] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous P087_1513F_swapping_problem struct 1")) "l")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_P087_1513F_swapping_problem_S1.lookup_Anonymous_P087_1513F_swapping_problem_S1_l x)

theorem CRecordLayouts.RecordAnonymous_P087_1513F_swapping_problem_S1.addr_Anonymous_P087_1513F_swapping_problem_S1_r [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_P087_1513F_swapping_problem_S1] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous P087_1513F_swapping_problem struct 1")) "r")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_P087_1513F_swapping_problem_S1.lookup_Anonymous_P087_1513F_swapping_problem_S1_r x)

instance programRecordAnonymous_P087_1513F_swapping_problem_S1Layout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.RecordAnonymous_P087_1513F_swapping_problem_S1 := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_Anonymous_P087_1513F_swapping_problem_S1_l := fun x => rfl
    lookup_Anonymous_P087_1513F_swapping_problem_S1_r := fun x => rfl
  }

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_c_program
