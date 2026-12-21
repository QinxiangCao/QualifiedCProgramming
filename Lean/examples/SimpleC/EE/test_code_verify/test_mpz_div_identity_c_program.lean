import SimpleC.SL.SeparationLogic

import SimpleC.EE.test_code_verify.gmp_def_h_program
namespace SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

open SimpleC.EE.test_code_verify.gmp_def_h_program
def ProgramLayoutFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type := fun name =>
    if name == "gmp_div_inverse" then some 16 else
    if name == "__mpz_struct" then some 12 else
    none
  sizeof_union_type := fun name =>
    none
  sizeof_enum_type := fun name =>
    if name == "mpz_div_round_mode" then some 4 else
    none
  sizeof_alias_type := fun name =>
    if name == "mpz_srcptr" then some 4 else
    if name == "mpz_ptr" then some 4 else
    if name == "mpz_t" then some 12 else
    if name == "__mpz_struct" then some 12 else
    if name == "__uint128_t" then some 16 else
    if name == "__int128_t" then some 16 else
    if name == "gmp_div_inverse" then some 16 else
    if name == "mpz_div_round_mode" then some 4 else
    none
  field_type := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "gmp_div_inverse" && field == "shift" then some (COT_base FET_uint) else
      if record == "gmp_div_inverse" && field == "d1" then some (COT_base FET_uint) else
      if record == "gmp_div_inverse" && field == "d0" then some (COT_base FET_uint) else
      if record == "gmp_div_inverse" && field == "di" then some (COT_base FET_uint) else
      if record == "__mpz_struct" && field == "_mp_alloc" then some (COT_base FET_int) else
      if record == "__mpz_struct" && field == "_mp_size" then some (COT_base FET_int) else
      if record == "__mpz_struct" && field == "_mp_d" then some (COT_base FET_ptr) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "__mpz_struct" && field == "_mp_alloc" then some (COT_base FET_int) else
      if record == "__mpz_struct" && field == "_mp_size" then some (COT_base FET_int) else
      if record == "__mpz_struct" && field == "_mp_d" then some (COT_base FET_ptr) else
      if record == "gmp_div_inverse" && field == "shift" then some (COT_base FET_uint) else
      if record == "gmp_div_inverse" && field == "d1" then some (COT_base FET_uint) else
      if record == "gmp_div_inverse" && field == "d0" then some (COT_base FET_uint) else
      if record == "gmp_div_inverse" && field == "di" then some (COT_base FET_uint) else
      none
    | _ => none
  field_offset := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "gmp_div_inverse" && field == "shift" then some (0) else
      if record == "gmp_div_inverse" && field == "d1" then some (4) else
      if record == "gmp_div_inverse" && field == "d0" then some (8) else
      if record == "gmp_div_inverse" && field == "di" then some (12) else
      if record == "__mpz_struct" && field == "_mp_alloc" then some (0) else
      if record == "__mpz_struct" && field == "_mp_size" then some (4) else
      if record == "__mpz_struct" && field == "_mp_d" then some (8) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "__mpz_struct" && field == "_mp_alloc" then some (0) else
      if record == "__mpz_struct" && field == "_mp_size" then some (4) else
      if record == "__mpz_struct" && field == "_mp_d" then some (8) else
      if record == "gmp_div_inverse" && field == "shift" then some (0) else
      if record == "gmp_div_inverse" && field == "d1" then some (4) else
      if record == "gmp_div_inverse" && field == "d0" then some (8) else
      if record == "gmp_div_inverse" && field == "di" then some (12) else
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

theorem sizeof_struct_gmp_div_inverse_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "gmp_div_inverse") = some 16 := rfl

theorem field_address_struct_gmp_div_inverse_shift_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "gmp_div_inverse")) "shift" = some (base + 0) := rfl

theorem field_type_struct_gmp_div_inverse_shift_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "gmp_div_inverse")) "shift" = some (COT_base FET_uint) := rfl

theorem eval_addr_expr_struct_gmp_div_inverse_shift_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "gmp_div_inverse")) "shift")) = some (base + 0) := rfl

theorem field_address_struct_gmp_div_inverse_d1_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "gmp_div_inverse")) "d1" = some (base + 4) := rfl

theorem field_type_struct_gmp_div_inverse_d1_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "gmp_div_inverse")) "d1" = some (COT_base FET_uint) := rfl

theorem eval_addr_expr_struct_gmp_div_inverse_d1_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "gmp_div_inverse")) "d1")) = some (base + 4) := rfl

theorem field_address_struct_gmp_div_inverse_d0_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "gmp_div_inverse")) "d0" = some (base + 8) := rfl

theorem field_type_struct_gmp_div_inverse_d0_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "gmp_div_inverse")) "d0" = some (COT_base FET_uint) := rfl

theorem eval_addr_expr_struct_gmp_div_inverse_d0_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "gmp_div_inverse")) "d0")) = some (base + 8) := rfl

theorem field_address_struct_gmp_div_inverse_di_2_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "gmp_div_inverse")) "di" = some (base + 12) := rfl

theorem field_type_struct_gmp_div_inverse_di_2_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "gmp_div_inverse")) "di" = some (COT_base FET_uint) := rfl

theorem eval_addr_expr_struct_gmp_div_inverse_di_2_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "gmp_div_inverse")) "di")) = some (base + 12) := rfl

theorem sizeof_alias_struct_tag_gmp_div_inverse_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "gmp_div_inverse") = some 16 := rfl

theorem field_address_alias_struct_tag_gmp_div_inverse_shift_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "gmp_div_inverse")) "shift" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_gmp_div_inverse_shift_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "gmp_div_inverse")) "shift" = some (COT_base FET_uint) := rfl

theorem eval_addr_expr_alias_struct_tag_gmp_div_inverse_shift_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "gmp_div_inverse")) "shift")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_gmp_div_inverse_d1_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "gmp_div_inverse")) "d1" = some (base + 4) := rfl

theorem field_type_alias_struct_tag_gmp_div_inverse_d1_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "gmp_div_inverse")) "d1" = some (COT_base FET_uint) := rfl

theorem eval_addr_expr_alias_struct_tag_gmp_div_inverse_d1_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "gmp_div_inverse")) "d1")) = some (base + 4) := rfl

theorem field_address_alias_struct_tag_gmp_div_inverse_d0_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "gmp_div_inverse")) "d0" = some (base + 8) := rfl

theorem field_type_alias_struct_tag_gmp_div_inverse_d0_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "gmp_div_inverse")) "d0" = some (COT_base FET_uint) := rfl

theorem eval_addr_expr_alias_struct_tag_gmp_div_inverse_d0_2_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "gmp_div_inverse")) "d0")) = some (base + 8) := rfl

theorem field_address_alias_struct_tag_gmp_div_inverse_di_2_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "gmp_div_inverse")) "di" = some (base + 12) := rfl

theorem field_type_alias_struct_tag_gmp_div_inverse_di_2_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "gmp_div_inverse")) "di" = some (COT_base FET_uint) := rfl

theorem eval_addr_expr_alias_struct_tag_gmp_div_inverse_di_2_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "gmp_div_inverse")) "di")) = some (base + 12) := rfl

theorem sizeof_struct___mpz_struct_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "__mpz_struct") = some 12 := rfl

theorem field_address_struct___mpz_struct__mp_alloc_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "__mpz_struct")) "_mp_alloc" = some (base + 0) := rfl

theorem field_type_struct___mpz_struct__mp_alloc_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "__mpz_struct")) "_mp_alloc" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct___mpz_struct__mp_alloc_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "__mpz_struct")) "_mp_alloc")) = some (base + 0) := rfl

theorem field_address_struct___mpz_struct__mp_size_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "__mpz_struct")) "_mp_size" = some (base + 4) := rfl

theorem field_type_struct___mpz_struct__mp_size_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "__mpz_struct")) "_mp_size" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct___mpz_struct__mp_size_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "__mpz_struct")) "_mp_size")) = some (base + 4) := rfl

theorem field_address_struct___mpz_struct__mp_d_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "__mpz_struct")) "_mp_d" = some (base + 8) := rfl

theorem field_type_struct___mpz_struct__mp_d_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "__mpz_struct")) "_mp_d" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct___mpz_struct__mp_d_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "__mpz_struct")) "_mp_d")) = some (base + 8) := rfl

theorem sizeof_enum_mpz_div_round_mode_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_enum "mpz_div_round_mode") = some 4 := rfl

theorem sizeof_alias_enum_tag_mpz_div_round_mode_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "mpz_div_round_mode") = some 4 := rfl

theorem sizeof_alias_mpz_srcptr_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "mpz_srcptr") = some 4 := rfl

theorem sizeof_alias_mpz_ptr_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "mpz_ptr") = some 4 := rfl

theorem sizeof_alias_mpz_t_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "mpz_t") = some 12 := rfl

theorem sizeof_alias___mpz_struct_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "__mpz_struct") = some 12 := rfl

theorem field_address_alias___mpz_struct__mp_alloc_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "__mpz_struct")) "_mp_alloc" = some (base + 0) := rfl

theorem field_type_alias___mpz_struct__mp_alloc_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "__mpz_struct")) "_mp_alloc" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias___mpz_struct__mp_alloc_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "__mpz_struct")) "_mp_alloc")) = some (base + 0) := rfl

theorem field_address_alias___mpz_struct__mp_size_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "__mpz_struct")) "_mp_size" = some (base + 4) := rfl

theorem field_type_alias___mpz_struct__mp_size_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "__mpz_struct")) "_mp_size" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias___mpz_struct__mp_size_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "__mpz_struct")) "_mp_size")) = some (base + 4) := rfl

theorem field_address_alias___mpz_struct__mp_d_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "__mpz_struct")) "_mp_d" = some (base + 8) := rfl

theorem field_type_alias___mpz_struct__mp_d_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "__mpz_struct")) "_mp_d" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias___mpz_struct__mp_d_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "__mpz_struct")) "_mp_d")) = some (base + 8) := rfl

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


instance programRecordgmp_div_inverseLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    SimpleC.EE.test_code_verify.gmp_def_h_program.CRecordLayouts.Recordgmp_div_inverse := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_gmp_div_inverse_shift := fun x => rfl
    lookup_gmp_div_inverse_d1 := fun x => rfl
    lookup_gmp_div_inverse_d0 := fun x => rfl
    lookup_gmp_div_inverse_di := fun x => rfl
  }


instance programRecord__mpz_structLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    SimpleC.EE.test_code_verify.gmp_def_h_program.CRecordLayouts.Record__mpz_struct := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup___mpz_struct__mp_alloc := fun x => rfl
    lookup___mpz_struct__mp_size := fun x => rfl
    lookup___mpz_struct__mp_d := fun x => rfl
  }

end SimpleC.EE.test_code_verify.test_mpz_div_identity_c_program
