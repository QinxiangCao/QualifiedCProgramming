import SimpleC.SL.SeparationLogic

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def ProgramLayoutFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type := fun name =>
    if name == "anonymous P059_1468J_road_reform struct 1" then some 16 else
    none
  sizeof_union_type := fun name =>
    none
  sizeof_enum_type := fun name =>
    none
  sizeof_alias_type := fun name =>
    if name == "size_t" then some 4 else
    if name == "Edge" then some 16 else
    if name == "__uint128_t" then some 16 else
    if name == "__int128_t" then some 16 else
    none
  field_type := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "anonymous P059_1468J_road_reform struct 1" && field == "u" then some (COT_base FET_int) else
      if record == "anonymous P059_1468J_road_reform struct 1" && field == "v" then some (COT_base FET_int) else
      if record == "anonymous P059_1468J_road_reform struct 1" && field == "w" then some (COT_base FET_int64) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "Edge" && field == "u" then some (COT_base FET_int) else
      if record == "Edge" && field == "v" then some (COT_base FET_int) else
      if record == "Edge" && field == "w" then some (COT_base FET_int64) else
      if record == "anonymous P059_1468J_road_reform struct 1" && field == "u" then some (COT_base FET_int) else
      if record == "anonymous P059_1468J_road_reform struct 1" && field == "v" then some (COT_base FET_int) else
      if record == "anonymous P059_1468J_road_reform struct 1" && field == "w" then some (COT_base FET_int64) else
      none
    | _ => none
  field_offset := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "anonymous P059_1468J_road_reform struct 1" && field == "u" then some (0) else
      if record == "anonymous P059_1468J_road_reform struct 1" && field == "v" then some (4) else
      if record == "anonymous P059_1468J_road_reform struct 1" && field == "w" then some (8) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "Edge" && field == "u" then some (0) else
      if record == "Edge" && field == "v" then some (4) else
      if record == "Edge" && field == "w" then some (8) else
      if record == "anonymous P059_1468J_road_reform struct 1" && field == "u" then some (0) else
      if record == "anonymous P059_1468J_road_reform struct 1" && field == "v" then some (4) else
      if record == "anonymous P059_1468J_road_reform struct 1" && field == "w" then some (8) else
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

theorem sizeof_struct_anonymous_P059_1468J_road_reform_struct_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "anonymous P059_1468J_road_reform struct 1") = some 16 := rfl

theorem field_address_struct_anonymous_P059_1468J_road_reform_struct_1_u_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "anonymous P059_1468J_road_reform struct 1")) "u" = some (base + 0) := rfl

theorem field_type_struct_anonymous_P059_1468J_road_reform_struct_1_u_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "anonymous P059_1468J_road_reform struct 1")) "u" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_anonymous_P059_1468J_road_reform_struct_1_u_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "anonymous P059_1468J_road_reform struct 1")) "u")) = some (base + 0) := rfl

theorem field_address_struct_anonymous_P059_1468J_road_reform_struct_1_v_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "anonymous P059_1468J_road_reform struct 1")) "v" = some (base + 4) := rfl

theorem field_type_struct_anonymous_P059_1468J_road_reform_struct_1_v_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "anonymous P059_1468J_road_reform struct 1")) "v" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_anonymous_P059_1468J_road_reform_struct_1_v_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "anonymous P059_1468J_road_reform struct 1")) "v")) = some (base + 4) := rfl

theorem field_address_struct_anonymous_P059_1468J_road_reform_struct_1_w_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "anonymous P059_1468J_road_reform struct 1")) "w" = some (base + 8) := rfl

theorem field_type_struct_anonymous_P059_1468J_road_reform_struct_1_w_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "anonymous P059_1468J_road_reform struct 1")) "w" = some (COT_base FET_int64) := rfl

theorem eval_addr_expr_struct_anonymous_P059_1468J_road_reform_struct_1_w_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "anonymous P059_1468J_road_reform struct 1")) "w")) = some (base + 8) := rfl

theorem field_address_alias_struct_tag_anonymous_P059_1468J_road_reform_struct_1_u_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous P059_1468J_road_reform struct 1")) "u" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_anonymous_P059_1468J_road_reform_struct_1_u_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous P059_1468J_road_reform struct 1")) "u" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_anonymous_P059_1468J_road_reform_struct_1_u_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous P059_1468J_road_reform struct 1")) "u")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_anonymous_P059_1468J_road_reform_struct_1_v_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous P059_1468J_road_reform struct 1")) "v" = some (base + 4) := rfl

theorem field_type_alias_struct_tag_anonymous_P059_1468J_road_reform_struct_1_v_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous P059_1468J_road_reform struct 1")) "v" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_anonymous_P059_1468J_road_reform_struct_1_v_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous P059_1468J_road_reform struct 1")) "v")) = some (base + 4) := rfl

theorem field_address_alias_struct_tag_anonymous_P059_1468J_road_reform_struct_1_w_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous P059_1468J_road_reform struct 1")) "w" = some (base + 8) := rfl

theorem field_type_alias_struct_tag_anonymous_P059_1468J_road_reform_struct_1_w_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous P059_1468J_road_reform struct 1")) "w" = some (COT_base FET_int64) := rfl

theorem eval_addr_expr_alias_struct_tag_anonymous_P059_1468J_road_reform_struct_1_w_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous P059_1468J_road_reform struct 1")) "w")) = some (base + 8) := rfl

theorem sizeof_alias_size_t_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "size_t") = some 4 := rfl

theorem sizeof_alias_Edge_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "Edge") = some 16 := rfl

theorem field_address_alias_Edge_u_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "Edge")) "u" = some (base + 0) := rfl

theorem field_type_alias_Edge_u_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "Edge")) "u" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_Edge_u_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "Edge")) "u")) = some (base + 0) := rfl

theorem field_address_alias_Edge_v_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "Edge")) "v" = some (base + 4) := rfl

theorem field_type_alias_Edge_v_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "Edge")) "v" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_Edge_v_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "Edge")) "v")) = some (base + 4) := rfl

theorem field_address_alias_Edge_w_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "Edge")) "w" = some (base + 8) := rfl

theorem field_type_alias_Edge_w_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "Edge")) "w" = some (COT_base FET_int64) := rfl

theorem eval_addr_expr_alias_Edge_w_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "Edge")) "w")) = some (base + 8) := rfl

theorem sizeof_alias___uint128_t_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "__uint128_t") = some 16 := rfl

theorem sizeof_alias___int128_t_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "__int128_t") = some 16 := rfl

-- Only address facts used by byte coverage; no sizeof or architecture is fixed.
-- Keep layout classes separate from data types such as RecordFooLayout.
class CRecordLayouts.RecordAnonymous_P059_1468J_road_reform_S1 [CEnv] [SacArchContext] : Prop where
  lookup_Anonymous_P059_1468J_road_reform_S1_u : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous P059_1468J_road_reform struct 1")) "u")) = some (x + 0)
  lookup_Anonymous_P059_1468J_road_reform_S1_v : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous P059_1468J_road_reform struct 1")) "v")) = some (x + 4)
  lookup_Anonymous_P059_1468J_road_reform_S1_w : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous P059_1468J_road_reform struct 1")) "w")) = some (x + 8)

theorem CRecordLayouts.RecordAnonymous_P059_1468J_road_reform_S1.addr_Anonymous_P059_1468J_road_reform_S1_u [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_P059_1468J_road_reform_S1] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous P059_1468J_road_reform struct 1")) "u")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_P059_1468J_road_reform_S1.lookup_Anonymous_P059_1468J_road_reform_S1_u x)

theorem CRecordLayouts.RecordAnonymous_P059_1468J_road_reform_S1.addr_Anonymous_P059_1468J_road_reform_S1_v [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_P059_1468J_road_reform_S1] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous P059_1468J_road_reform struct 1")) "v")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_P059_1468J_road_reform_S1.lookup_Anonymous_P059_1468J_road_reform_S1_v x)

theorem CRecordLayouts.RecordAnonymous_P059_1468J_road_reform_S1.addr_Anonymous_P059_1468J_road_reform_S1_w [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_P059_1468J_road_reform_S1] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous P059_1468J_road_reform struct 1")) "w")) = x + 8 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_P059_1468J_road_reform_S1.lookup_Anonymous_P059_1468J_road_reform_S1_w x)

instance programRecordAnonymous_P059_1468J_road_reform_S1Layout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.RecordAnonymous_P059_1468J_road_reform_S1 := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_Anonymous_P059_1468J_road_reform_S1_u := fun x => rfl
    lookup_Anonymous_P059_1468J_road_reform_S1_v := fun x => rfl
    lookup_Anonymous_P059_1468J_road_reform_S1_w := fun x => rfl
  }

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_c_program
