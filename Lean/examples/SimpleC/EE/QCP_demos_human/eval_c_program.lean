import SimpleC.SL.SeparationLogic

namespace SimpleC.EE.QCP_demos_human.eval_c_program

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def ProgramLayoutFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type := fun name =>
    if name == "anonymous eval struct 4" then some 8 else
    if name == "anonymous eval struct 3" then some 12 else
    if name == "anonymous eval struct 2" then some 4 else
    if name == "anonymous eval struct 1" then some 4 else
    if name == "expr" then some 16 else
    none
  sizeof_union_type := fun name =>
    if name == "anonymous eval union 1" then some 12 else
    none
  sizeof_enum_type := fun name =>
    if name == "ExprType" then some 4 else
    if name == "UnOpType" then some 4 else
    if name == "BinOpType" then some 4 else
    none
  sizeof_alias_type := fun name =>
    if name == "__uint128_t" then some 16 else
    if name == "__int128_t" then some 16 else
    if name == "expr" then some 16 else
    if name == "ExprType" then some 4 else
    if name == "UnOpType" then some 4 else
    if name == "BinOpType" then some 4 else
    none
  field_type := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "anonymous eval struct 4" && field == "op" then some (COT_base (FET_enum "UnOpType")) else
      if record == "anonymous eval struct 4" && field == "arg" then some (COT_base FET_ptr) else
      if record == "anonymous eval struct 3" && field == "op" then some (COT_base (FET_enum "BinOpType")) else
      if record == "anonymous eval struct 3" && field == "left" then some (COT_base FET_ptr) else
      if record == "anonymous eval struct 3" && field == "right" then some (COT_base FET_ptr) else
      if record == "anonymous eval struct 2" && field == "name" then some (COT_base FET_int) else
      if record == "anonymous eval struct 1" && field == "value" then some (COT_base FET_int) else
      if record == "expr" && field == "t" then some (COT_base (FET_enum "ExprType")) else
      if record == "expr" && field == "d" then some (COT_base (FET_union "anonymous eval union 1")) else
      none
    | COT_base (FET_union record) =>
      if record == "anonymous eval union 1" && field == "CONST" then some (COT_base (FET_struct "anonymous eval struct 1")) else
      if record == "anonymous eval union 1" && field == "VAR" then some (COT_base (FET_struct "anonymous eval struct 2")) else
      if record == "anonymous eval union 1" && field == "BINOP" then some (COT_base (FET_struct "anonymous eval struct 3")) else
      if record == "anonymous eval union 1" && field == "UNOP" then some (COT_base (FET_struct "anonymous eval struct 4")) else
      none
    | COT_base (FET_alias record) =>
      if record == "anonymous eval struct 4" && field == "op" then some (COT_base (FET_enum "UnOpType")) else
      if record == "anonymous eval struct 4" && field == "arg" then some (COT_base FET_ptr) else
      if record == "anonymous eval struct 3" && field == "op" then some (COT_base (FET_enum "BinOpType")) else
      if record == "anonymous eval struct 3" && field == "left" then some (COT_base FET_ptr) else
      if record == "anonymous eval struct 3" && field == "right" then some (COT_base FET_ptr) else
      if record == "anonymous eval struct 2" && field == "name" then some (COT_base FET_int) else
      if record == "anonymous eval struct 1" && field == "value" then some (COT_base FET_int) else
      if record == "expr" && field == "t" then some (COT_base (FET_enum "ExprType")) else
      if record == "expr" && field == "d" then some (COT_base (FET_union "anonymous eval union 1")) else
      if record == "anonymous eval union 1" && field == "CONST" then some (COT_base (FET_struct "anonymous eval struct 1")) else
      if record == "anonymous eval union 1" && field == "VAR" then some (COT_base (FET_struct "anonymous eval struct 2")) else
      if record == "anonymous eval union 1" && field == "BINOP" then some (COT_base (FET_struct "anonymous eval struct 3")) else
      if record == "anonymous eval union 1" && field == "UNOP" then some (COT_base (FET_struct "anonymous eval struct 4")) else
      none
    | _ => none
  field_offset := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "anonymous eval struct 4" && field == "op" then some (0) else
      if record == "anonymous eval struct 4" && field == "arg" then some (4) else
      if record == "anonymous eval struct 3" && field == "op" then some (0) else
      if record == "anonymous eval struct 3" && field == "left" then some (4) else
      if record == "anonymous eval struct 3" && field == "right" then some (8) else
      if record == "anonymous eval struct 2" && field == "name" then some (0) else
      if record == "anonymous eval struct 1" && field == "value" then some (0) else
      if record == "expr" && field == "t" then some (0) else
      if record == "expr" && field == "d" then some (4) else
      none
    | COT_base (FET_union record) =>
      if record == "anonymous eval union 1" && field == "CONST" then some (0) else
      if record == "anonymous eval union 1" && field == "VAR" then some (0) else
      if record == "anonymous eval union 1" && field == "BINOP" then some (0) else
      if record == "anonymous eval union 1" && field == "UNOP" then some (0) else
      none
    | COT_base (FET_alias record) =>
      if record == "anonymous eval struct 4" && field == "op" then some (0) else
      if record == "anonymous eval struct 4" && field == "arg" then some (4) else
      if record == "anonymous eval struct 3" && field == "op" then some (0) else
      if record == "anonymous eval struct 3" && field == "left" then some (4) else
      if record == "anonymous eval struct 3" && field == "right" then some (8) else
      if record == "anonymous eval struct 2" && field == "name" then some (0) else
      if record == "anonymous eval struct 1" && field == "value" then some (0) else
      if record == "expr" && field == "t" then some (0) else
      if record == "expr" && field == "d" then some (4) else
      if record == "anonymous eval union 1" && field == "CONST" then some (0) else
      if record == "anonymous eval union 1" && field == "VAR" then some (0) else
      if record == "anonymous eval union 1" && field == "BINOP" then some (0) else
      if record == "anonymous eval union 1" && field == "UNOP" then some (0) else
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

theorem sizeof_struct_anonymous_eval_struct_4_5 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "anonymous eval struct 4") = some 8 := rfl

theorem field_address_struct_anonymous_eval_struct_4_op_5_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "anonymous eval struct 4")) "op" = some (base + 0) := rfl

theorem field_type_struct_anonymous_eval_struct_4_op_5_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "anonymous eval struct 4")) "op" = some (COT_base (FET_enum "UnOpType")) := rfl

theorem eval_addr_expr_struct_anonymous_eval_struct_4_op_5_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "anonymous eval struct 4")) "op")) = some (base + 0) := rfl

theorem field_address_struct_anonymous_eval_struct_4_arg_5_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "anonymous eval struct 4")) "arg" = some (base + 4) := rfl

theorem field_type_struct_anonymous_eval_struct_4_arg_5_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "anonymous eval struct 4")) "arg" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_anonymous_eval_struct_4_arg_5_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "anonymous eval struct 4")) "arg")) = some (base + 4) := rfl

theorem field_address_alias_struct_tag_anonymous_eval_struct_4_op_5_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous eval struct 4")) "op" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_anonymous_eval_struct_4_op_5_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous eval struct 4")) "op" = some (COT_base (FET_enum "UnOpType")) := rfl

theorem eval_addr_expr_alias_struct_tag_anonymous_eval_struct_4_op_5_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous eval struct 4")) "op")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_anonymous_eval_struct_4_arg_5_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous eval struct 4")) "arg" = some (base + 4) := rfl

theorem field_type_alias_struct_tag_anonymous_eval_struct_4_arg_5_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous eval struct 4")) "arg" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_anonymous_eval_struct_4_arg_5_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous eval struct 4")) "arg")) = some (base + 4) := rfl

theorem sizeof_struct_anonymous_eval_struct_3_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "anonymous eval struct 3") = some 12 := rfl

theorem field_address_struct_anonymous_eval_struct_3_op_4_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "anonymous eval struct 3")) "op" = some (base + 0) := rfl

theorem field_type_struct_anonymous_eval_struct_3_op_4_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "anonymous eval struct 3")) "op" = some (COT_base (FET_enum "BinOpType")) := rfl

theorem eval_addr_expr_struct_anonymous_eval_struct_3_op_4_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "anonymous eval struct 3")) "op")) = some (base + 0) := rfl

theorem field_address_struct_anonymous_eval_struct_3_left_4_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "anonymous eval struct 3")) "left" = some (base + 4) := rfl

theorem field_type_struct_anonymous_eval_struct_3_left_4_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "anonymous eval struct 3")) "left" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_anonymous_eval_struct_3_left_4_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "anonymous eval struct 3")) "left")) = some (base + 4) := rfl

theorem field_address_struct_anonymous_eval_struct_3_right_4_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "anonymous eval struct 3")) "right" = some (base + 8) := rfl

theorem field_type_struct_anonymous_eval_struct_3_right_4_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "anonymous eval struct 3")) "right" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_anonymous_eval_struct_3_right_4_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "anonymous eval struct 3")) "right")) = some (base + 8) := rfl

theorem field_address_alias_struct_tag_anonymous_eval_struct_3_op_4_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous eval struct 3")) "op" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_anonymous_eval_struct_3_op_4_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous eval struct 3")) "op" = some (COT_base (FET_enum "BinOpType")) := rfl

theorem eval_addr_expr_alias_struct_tag_anonymous_eval_struct_3_op_4_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous eval struct 3")) "op")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_anonymous_eval_struct_3_left_4_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous eval struct 3")) "left" = some (base + 4) := rfl

theorem field_type_alias_struct_tag_anonymous_eval_struct_3_left_4_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous eval struct 3")) "left" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_anonymous_eval_struct_3_left_4_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous eval struct 3")) "left")) = some (base + 4) := rfl

theorem field_address_alias_struct_tag_anonymous_eval_struct_3_right_4_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous eval struct 3")) "right" = some (base + 8) := rfl

theorem field_type_alias_struct_tag_anonymous_eval_struct_3_right_4_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous eval struct 3")) "right" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_anonymous_eval_struct_3_right_4_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous eval struct 3")) "right")) = some (base + 8) := rfl

theorem sizeof_struct_anonymous_eval_struct_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "anonymous eval struct 2") = some 4 := rfl

theorem field_address_struct_anonymous_eval_struct_2_name_3_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "anonymous eval struct 2")) "name" = some (base + 0) := rfl

theorem field_type_struct_anonymous_eval_struct_2_name_3_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "anonymous eval struct 2")) "name" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_anonymous_eval_struct_2_name_3_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "anonymous eval struct 2")) "name")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_anonymous_eval_struct_2_name_3_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous eval struct 2")) "name" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_anonymous_eval_struct_2_name_3_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous eval struct 2")) "name" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_anonymous_eval_struct_2_name_3_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous eval struct 2")) "name")) = some (base + 0) := rfl

theorem sizeof_struct_anonymous_eval_struct_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "anonymous eval struct 1") = some 4 := rfl

theorem field_address_struct_anonymous_eval_struct_1_value_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "anonymous eval struct 1")) "value" = some (base + 0) := rfl

theorem field_type_struct_anonymous_eval_struct_1_value_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "anonymous eval struct 1")) "value" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_anonymous_eval_struct_1_value_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "anonymous eval struct 1")) "value")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_anonymous_eval_struct_1_value_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous eval struct 1")) "value" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_anonymous_eval_struct_1_value_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous eval struct 1")) "value" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_anonymous_eval_struct_1_value_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous eval struct 1")) "value")) = some (base + 0) := rfl

theorem sizeof_struct_expr_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "expr") = some 16 := rfl

theorem field_address_struct_expr_t_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "expr")) "t" = some (base + 0) := rfl

theorem field_type_struct_expr_t_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "expr")) "t" = some (COT_base (FET_enum "ExprType")) := rfl

theorem eval_addr_expr_struct_expr_t_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "expr")) "t")) = some (base + 0) := rfl

theorem field_address_struct_expr_d_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "expr")) "d" = some (base + 4) := rfl

theorem field_type_struct_expr_d_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "expr")) "d" = some (COT_base (FET_union "anonymous eval union 1")) := rfl

theorem eval_addr_expr_struct_expr_d_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "expr")) "d")) = some (base + 4) := rfl

theorem sizeof_alias_struct_tag_expr_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "expr") = some 16 := rfl

theorem field_address_alias_struct_tag_expr_t_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "expr")) "t" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_expr_t_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "expr")) "t" = some (COT_base (FET_enum "ExprType")) := rfl

theorem eval_addr_expr_alias_struct_tag_expr_t_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "expr")) "t")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_expr_d_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "expr")) "d" = some (base + 4) := rfl

theorem field_type_alias_struct_tag_expr_d_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "expr")) "d" = some (COT_base (FET_union "anonymous eval union 1")) := rfl

theorem eval_addr_expr_alias_struct_tag_expr_d_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "expr")) "d")) = some (base + 4) := rfl

theorem sizeof_union_anonymous_eval_union_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_union "anonymous eval union 1") = some 12 := rfl

theorem field_address_union_anonymous_eval_union_1_CONST_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_union "anonymous eval union 1")) "CONST" = some (base + 0) := rfl

theorem field_type_union_anonymous_eval_union_1_CONST_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_union "anonymous eval union 1")) "CONST" = some (COT_base (FET_struct "anonymous eval struct 1")) := rfl

theorem eval_addr_expr_union_anonymous_eval_union_1_CONST_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_union "anonymous eval union 1")) "CONST")) = some (base + 0) := rfl

theorem field_address_union_anonymous_eval_union_1_VAR_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_union "anonymous eval union 1")) "VAR" = some (base + 0) := rfl

theorem field_type_union_anonymous_eval_union_1_VAR_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_union "anonymous eval union 1")) "VAR" = some (COT_base (FET_struct "anonymous eval struct 2")) := rfl

theorem eval_addr_expr_union_anonymous_eval_union_1_VAR_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_union "anonymous eval union 1")) "VAR")) = some (base + 0) := rfl

theorem field_address_union_anonymous_eval_union_1_BINOP_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_union "anonymous eval union 1")) "BINOP" = some (base + 0) := rfl

theorem field_type_union_anonymous_eval_union_1_BINOP_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_union "anonymous eval union 1")) "BINOP" = some (COT_base (FET_struct "anonymous eval struct 3")) := rfl

theorem eval_addr_expr_union_anonymous_eval_union_1_BINOP_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_union "anonymous eval union 1")) "BINOP")) = some (base + 0) := rfl

theorem field_address_union_anonymous_eval_union_1_UNOP_1_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_union "anonymous eval union 1")) "UNOP" = some (base + 0) := rfl

theorem field_type_union_anonymous_eval_union_1_UNOP_1_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_union "anonymous eval union 1")) "UNOP" = some (COT_base (FET_struct "anonymous eval struct 4")) := rfl

theorem eval_addr_expr_union_anonymous_eval_union_1_UNOP_1_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_union "anonymous eval union 1")) "UNOP")) = some (base + 0) := rfl

theorem field_address_alias_union_tag_anonymous_eval_union_1_CONST_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous eval union 1")) "CONST" = some (base + 0) := rfl

theorem field_type_alias_union_tag_anonymous_eval_union_1_CONST_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous eval union 1")) "CONST" = some (COT_base (FET_struct "anonymous eval struct 1")) := rfl

theorem eval_addr_expr_alias_union_tag_anonymous_eval_union_1_CONST_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous eval union 1")) "CONST")) = some (base + 0) := rfl

theorem field_address_alias_union_tag_anonymous_eval_union_1_VAR_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous eval union 1")) "VAR" = some (base + 0) := rfl

theorem field_type_alias_union_tag_anonymous_eval_union_1_VAR_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous eval union 1")) "VAR" = some (COT_base (FET_struct "anonymous eval struct 2")) := rfl

theorem eval_addr_expr_alias_union_tag_anonymous_eval_union_1_VAR_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous eval union 1")) "VAR")) = some (base + 0) := rfl

theorem field_address_alias_union_tag_anonymous_eval_union_1_BINOP_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous eval union 1")) "BINOP" = some (base + 0) := rfl

theorem field_type_alias_union_tag_anonymous_eval_union_1_BINOP_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous eval union 1")) "BINOP" = some (COT_base (FET_struct "anonymous eval struct 3")) := rfl

theorem eval_addr_expr_alias_union_tag_anonymous_eval_union_1_BINOP_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous eval union 1")) "BINOP")) = some (base + 0) := rfl

theorem field_address_alias_union_tag_anonymous_eval_union_1_UNOP_1_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "anonymous eval union 1")) "UNOP" = some (base + 0) := rfl

theorem field_type_alias_union_tag_anonymous_eval_union_1_UNOP_1_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "anonymous eval union 1")) "UNOP" = some (COT_base (FET_struct "anonymous eval struct 4")) := rfl

theorem eval_addr_expr_alias_union_tag_anonymous_eval_union_1_UNOP_1_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "anonymous eval union 1")) "UNOP")) = some (base + 0) := rfl

theorem sizeof_enum_ExprType_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_enum "ExprType") = some 4 := rfl

theorem sizeof_alias_enum_tag_ExprType_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "ExprType") = some 4 := rfl

theorem sizeof_enum_UnOpType_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_enum "UnOpType") = some 4 := rfl

theorem sizeof_alias_enum_tag_UnOpType_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "UnOpType") = some 4 := rfl

theorem sizeof_enum_BinOpType_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_enum "BinOpType") = some 4 := rfl

theorem sizeof_alias_enum_tag_BinOpType_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "BinOpType") = some 4 := rfl

theorem sizeof_alias___uint128_t_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "__uint128_t") = some 16 := rfl

theorem sizeof_alias___int128_t_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "__int128_t") = some 16 := rfl

-- Only address facts used by byte coverage; no sizeof or architecture is fixed.
-- Keep layout classes separate from data types such as RecordFooLayout.
class CRecordLayouts.RecordAnonymous_eval_S4 [CEnv] [SacArchContext] : Prop where
  lookup_Anonymous_eval_S4_op : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 4")) "op")) = some (x + 0)
  lookup_Anonymous_eval_S4_arg : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 4")) "arg")) = some (x + 4)

theorem CRecordLayouts.RecordAnonymous_eval_S4.addr_Anonymous_eval_S4_op [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_eval_S4] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 4")) "op")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_eval_S4.lookup_Anonymous_eval_S4_op x)

theorem CRecordLayouts.RecordAnonymous_eval_S4.addr_Anonymous_eval_S4_arg [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_eval_S4] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 4")) "arg")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_eval_S4.lookup_Anonymous_eval_S4_arg x)

instance programRecordAnonymous_eval_S4Layout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.RecordAnonymous_eval_S4 := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_Anonymous_eval_S4_op := fun x => rfl
    lookup_Anonymous_eval_S4_arg := fun x => rfl
  }

-- Only address facts used by byte coverage; no sizeof or architecture is fixed.
-- Keep layout classes separate from data types such as RecordFooLayout.
class CRecordLayouts.RecordAnonymous_eval_S3 [CEnv] [SacArchContext] : Prop where
  lookup_Anonymous_eval_S3_op : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 3")) "op")) = some (x + 0)
  lookup_Anonymous_eval_S3_left : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 3")) "left")) = some (x + 4)
  lookup_Anonymous_eval_S3_right : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 3")) "right")) = some (x + 8)

theorem CRecordLayouts.RecordAnonymous_eval_S3.addr_Anonymous_eval_S3_op [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_eval_S3] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 3")) "op")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_eval_S3.lookup_Anonymous_eval_S3_op x)

theorem CRecordLayouts.RecordAnonymous_eval_S3.addr_Anonymous_eval_S3_left [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_eval_S3] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 3")) "left")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_eval_S3.lookup_Anonymous_eval_S3_left x)

theorem CRecordLayouts.RecordAnonymous_eval_S3.addr_Anonymous_eval_S3_right [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_eval_S3] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 3")) "right")) = x + 8 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_eval_S3.lookup_Anonymous_eval_S3_right x)

instance programRecordAnonymous_eval_S3Layout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.RecordAnonymous_eval_S3 := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_Anonymous_eval_S3_op := fun x => rfl
    lookup_Anonymous_eval_S3_left := fun x => rfl
    lookup_Anonymous_eval_S3_right := fun x => rfl
  }

-- Only address facts used by byte coverage; no sizeof or architecture is fixed.
-- Keep layout classes separate from data types such as RecordFooLayout.
class CRecordLayouts.RecordAnonymous_eval_S2 [CEnv] [SacArchContext] : Prop where
  lookup_Anonymous_eval_S2_name : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 2")) "name")) = some (x + 0)

theorem CRecordLayouts.RecordAnonymous_eval_S2.addr_Anonymous_eval_S2_name [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_eval_S2] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 2")) "name")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_eval_S2.lookup_Anonymous_eval_S2_name x)

instance programRecordAnonymous_eval_S2Layout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.RecordAnonymous_eval_S2 := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_Anonymous_eval_S2_name := fun x => rfl
  }

-- Only address facts used by byte coverage; no sizeof or architecture is fixed.
-- Keep layout classes separate from data types such as RecordFooLayout.
class CRecordLayouts.RecordAnonymous_eval_S1 [CEnv] [SacArchContext] : Prop where
  lookup_Anonymous_eval_S1_value : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 1")) "value")) = some (x + 0)

theorem CRecordLayouts.RecordAnonymous_eval_S1.addr_Anonymous_eval_S1_value [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_eval_S1] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "anonymous eval struct 1")) "value")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_eval_S1.lookup_Anonymous_eval_S1_value x)

instance programRecordAnonymous_eval_S1Layout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.RecordAnonymous_eval_S1 := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_Anonymous_eval_S1_value := fun x => rfl
  }

-- Only address facts used by byte coverage; no sizeof or architecture is fixed.
-- Keep layout classes separate from data types such as RecordFooLayout.
class CRecordLayouts.RecordAnonymous_eval_U1 [CEnv] [SacArchContext] : Prop extends CRecordLayouts.RecordAnonymous_eval_S1, CRecordLayouts.RecordAnonymous_eval_S2, CRecordLayouts.RecordAnonymous_eval_S3, CRecordLayouts.RecordAnonymous_eval_S4 where
  lookup_Anonymous_eval_U1_CONST : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous eval union 1")) "CONST")) = some (x + 0)
  lookup_Anonymous_eval_U1_VAR : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous eval union 1")) "VAR")) = some (x + 0)
  lookup_Anonymous_eval_U1_BINOP : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous eval union 1")) "BINOP")) = some (x + 0)
  lookup_Anonymous_eval_U1_UNOP : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous eval union 1")) "UNOP")) = some (x + 0)

theorem CRecordLayouts.RecordAnonymous_eval_U1.addr_Anonymous_eval_U1_CONST [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_eval_U1] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous eval union 1")) "CONST")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_eval_U1.lookup_Anonymous_eval_U1_CONST x)

theorem CRecordLayouts.RecordAnonymous_eval_U1.addr_Anonymous_eval_U1_VAR [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_eval_U1] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous eval union 1")) "VAR")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_eval_U1.lookup_Anonymous_eval_U1_VAR x)

theorem CRecordLayouts.RecordAnonymous_eval_U1.addr_Anonymous_eval_U1_BINOP [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_eval_U1] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous eval union 1")) "BINOP")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_eval_U1.lookup_Anonymous_eval_U1_BINOP x)

theorem CRecordLayouts.RecordAnonymous_eval_U1.addr_Anonymous_eval_U1_UNOP [CEnv] [SacArchContext] [CRecordLayouts.RecordAnonymous_eval_U1] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_union "anonymous eval union 1")) "UNOP")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.RecordAnonymous_eval_U1.lookup_Anonymous_eval_U1_UNOP x)

instance programRecordAnonymous_eval_U1Layout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.RecordAnonymous_eval_U1 := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_Anonymous_eval_S1_value := fun x => rfl
    lookup_Anonymous_eval_S2_name := fun x => rfl
    lookup_Anonymous_eval_S3_op := fun x => rfl
    lookup_Anonymous_eval_S3_left := fun x => rfl
    lookup_Anonymous_eval_S3_right := fun x => rfl
    lookup_Anonymous_eval_S4_op := fun x => rfl
    lookup_Anonymous_eval_S4_arg := fun x => rfl
    lookup_Anonymous_eval_U1_CONST := fun x => rfl
    lookup_Anonymous_eval_U1_VAR := fun x => rfl
    lookup_Anonymous_eval_U1_BINOP := fun x => rfl
    lookup_Anonymous_eval_U1_UNOP := fun x => rfl
  }

-- Only address facts used by byte coverage; no sizeof or architecture is fixed.
-- Keep layout classes separate from data types such as RecordFooLayout.
class CRecordLayouts.Recordexpr [CEnv] [SacArchContext] : Prop extends CRecordLayouts.RecordAnonymous_eval_U1 where
  lookup_expr_t : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "expr")) "t")) = some (x + 0)
  lookup_expr_d : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "expr")) "d")) = some (x + 4)

theorem CRecordLayouts.Recordexpr.addr_expr_t [CEnv] [SacArchContext] [CRecordLayouts.Recordexpr] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "expr")) "t")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.Recordexpr.lookup_expr_t x)

theorem CRecordLayouts.Recordexpr.addr_expr_d [CEnv] [SacArchContext] [CRecordLayouts.Recordexpr] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "expr")) "d")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.Recordexpr.lookup_expr_d x)

instance programRecordexprLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.Recordexpr := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_Anonymous_eval_S1_value := fun x => rfl
    lookup_Anonymous_eval_S2_name := fun x => rfl
    lookup_Anonymous_eval_S3_op := fun x => rfl
    lookup_Anonymous_eval_S3_left := fun x => rfl
    lookup_Anonymous_eval_S3_right := fun x => rfl
    lookup_Anonymous_eval_S4_op := fun x => rfl
    lookup_Anonymous_eval_S4_arg := fun x => rfl
    lookup_Anonymous_eval_U1_CONST := fun x => rfl
    lookup_Anonymous_eval_U1_VAR := fun x => rfl
    lookup_Anonymous_eval_U1_BINOP := fun x => rfl
    lookup_Anonymous_eval_U1_UNOP := fun x => rfl
    lookup_expr_t := fun x => rfl
    lookup_expr_d := fun x => rfl
  }

end SimpleC.EE.QCP_demos_human.eval_c_program
