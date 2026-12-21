import SimpleC.SL.SeparationLogic

namespace SimpleC.EE.test_code_verify.gmp_def_h_program

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def ProgramLayoutFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type := fun name =>
    if name == "gmp_div_inverse" then some 16 else
    if name == "__mpz_struct" then some 12 else
    none
  sizeof_union_type := fun name =>
    none
  sizeof_enum_type := fun name =>
    none
  sizeof_alias_type := fun name =>
    if name == "mpz_srcptr" then some 4 else
    if name == "mpz_ptr" then some 4 else
    if name == "mpz_t" then some 12 else
    if name == "__mpz_struct" then some 12 else
    if name == "gmp_div_inverse" then some 16 else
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
class CRecordLayouts.Recordgmp_div_inverse [CEnv] [SacArchContext] : Prop where
  lookup_gmp_div_inverse_shift : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "shift")) = some (x + 0)
  lookup_gmp_div_inverse_d1 : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d1")) = some (x + 4)
  lookup_gmp_div_inverse_d0 : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d0")) = some (x + 8)
  lookup_gmp_div_inverse_di : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "di")) = some (x + 12)

theorem CRecordLayouts.Recordgmp_div_inverse.addr_gmp_div_inverse_shift [CEnv] [SacArchContext] [CRecordLayouts.Recordgmp_div_inverse] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "shift")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.Recordgmp_div_inverse.lookup_gmp_div_inverse_shift x)

theorem CRecordLayouts.Recordgmp_div_inverse.addr_gmp_div_inverse_d1 [CEnv] [SacArchContext] [CRecordLayouts.Recordgmp_div_inverse] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d1")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.Recordgmp_div_inverse.lookup_gmp_div_inverse_d1 x)

theorem CRecordLayouts.Recordgmp_div_inverse.addr_gmp_div_inverse_d0 [CEnv] [SacArchContext] [CRecordLayouts.Recordgmp_div_inverse] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d0")) = x + 8 := eval_arrow_const_of_lookup (CRecordLayouts.Recordgmp_div_inverse.lookup_gmp_div_inverse_d0 x)

theorem CRecordLayouts.Recordgmp_div_inverse.addr_gmp_div_inverse_di [CEnv] [SacArchContext] [CRecordLayouts.Recordgmp_div_inverse] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "di")) = x + 12 := eval_arrow_const_of_lookup (CRecordLayouts.Recordgmp_div_inverse.lookup_gmp_div_inverse_di x)

instance programRecordgmp_div_inverseLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.Recordgmp_div_inverse := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_gmp_div_inverse_shift := fun x => rfl
    lookup_gmp_div_inverse_d1 := fun x => rfl
    lookup_gmp_div_inverse_d0 := fun x => rfl
    lookup_gmp_div_inverse_di := fun x => rfl
  }

structure Recordgmp_div_inverse where
  make_record_gmp_div_inverse ::
  gmp_div_inverse_shift : Int
  gmp_div_inverse_d1 : Int
  gmp_div_inverse_d0 : Int
  gmp_div_inverse_di : Int

export Recordgmp_div_inverse (make_record_gmp_div_inverse gmp_div_inverse_shift gmp_div_inverse_d1 gmp_div_inverse_d0 gmp_div_inverse_di)

def zero_record_gmp_div_inverse : Recordgmp_div_inverse :=
  make_record_gmp_div_inverse (0) (0) (0) (0)

instance : Inhabited Recordgmp_div_inverse := ⟨zero_record_gmp_div_inverse⟩


noncomputable def StructPaddinggmp_div_inverse [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  emp

noncomputable def StructPredgmp_div_inverse [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordgmp_div_inverse) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "shift"))) # UINT |-> (gmp_div_inverse_shift v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d1"))) # UINT |-> (gmp_div_inverse_d1 v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d0"))) # UINT |-> (gmp_div_inverse_d0 v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "di"))) # UINT |-> (gmp_div_inverse_di v)) **
  (StructPaddinggmp_div_inverse x)

noncomputable def UndefStructPredgmp_div_inverse [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "shift"))) # UINT |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d1"))) # UINT |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d0"))) # UINT |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "di"))) # UINT |->_) **
  (StructPaddinggmp_div_inverse x)

def update_record_gmp_div_inverse_shift (v : Recordgmp_div_inverse) (new_value : Int) : Recordgmp_div_inverse :=
  make_record_gmp_div_inverse new_value (gmp_div_inverse_d1 v) (gmp_div_inverse_d0 v) (gmp_div_inverse_di v)

noncomputable def StructPredgmp_div_inverse_remainder_shift [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordgmp_div_inverse) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d1"))) # UINT |-> (gmp_div_inverse_d1 v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d0"))) # UINT |-> (gmp_div_inverse_d0 v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "di"))) # UINT |-> (gmp_div_inverse_di v)) **
  (StructPaddinggmp_div_inverse x)

def update_record_gmp_div_inverse_d1 (v : Recordgmp_div_inverse) (new_value : Int) : Recordgmp_div_inverse :=
  make_record_gmp_div_inverse (gmp_div_inverse_shift v) new_value (gmp_div_inverse_d0 v) (gmp_div_inverse_di v)

noncomputable def StructPredgmp_div_inverse_remainder_d1 [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordgmp_div_inverse) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "shift"))) # UINT |-> (gmp_div_inverse_shift v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d0"))) # UINT |-> (gmp_div_inverse_d0 v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "di"))) # UINT |-> (gmp_div_inverse_di v)) **
  (StructPaddinggmp_div_inverse x)

def update_record_gmp_div_inverse_d0 (v : Recordgmp_div_inverse) (new_value : Int) : Recordgmp_div_inverse :=
  make_record_gmp_div_inverse (gmp_div_inverse_shift v) (gmp_div_inverse_d1 v) new_value (gmp_div_inverse_di v)

noncomputable def StructPredgmp_div_inverse_remainder_d0 [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordgmp_div_inverse) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "shift"))) # UINT |-> (gmp_div_inverse_shift v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d1"))) # UINT |-> (gmp_div_inverse_d1 v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "di"))) # UINT |-> (gmp_div_inverse_di v)) **
  (StructPaddinggmp_div_inverse x)

def update_record_gmp_div_inverse_di (v : Recordgmp_div_inverse) (new_value : Int) : Recordgmp_div_inverse :=
  make_record_gmp_div_inverse (gmp_div_inverse_shift v) (gmp_div_inverse_d1 v) (gmp_div_inverse_d0 v) new_value

noncomputable def StructPredgmp_div_inverse_remainder_di [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordgmp_div_inverse) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "shift"))) # UINT |-> (gmp_div_inverse_shift v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d1"))) # UINT |-> (gmp_div_inverse_d1 v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d0"))) # UINT |-> (gmp_div_inverse_d0 v)) **
  (StructPaddinggmp_div_inverse x)

theorem store_Predgmp_div_inverse_to_undef [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordgmp_div_inverse) :
    StructPredgmp_div_inverse x v |-- UndefStructPredgmp_div_inverse x := by
  unfold StructPredgmp_div_inverse UndefStructPredgmp_div_inverse
  apply SacContext.rules.toContext.derivable1_sepcon_mono
  ·
    apply SacContext.rules.toContext.derivable1_sepcon_mono
    ·
      apply SacContext.rules.toContext.derivable1_sepcon_mono
      ·
        apply SacContext.rules.toContext.derivable1_sepcon_mono
        ·
          exact (SimpleC.SL.StoreAux.StoreLibSig.store_uint_undef_store_uint (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "shift"))) (gmp_div_inverse_shift v))
        · exact (SimpleC.SL.StoreAux.StoreLibSig.store_uint_undef_store_uint (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d1"))) (gmp_div_inverse_d1 v))
      · exact (SimpleC.SL.StoreAux.StoreLibSig.store_uint_undef_store_uint (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d0"))) (gmp_div_inverse_d0 v))
    · exact (SimpleC.SL.StoreAux.StoreLibSig.store_uint_undef_store_uint (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "di"))) (gmp_div_inverse_di v))
  · cancel

theorem StructPaddinggmp_div_inverse_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) :
    StructPaddinggmp_div_inverse x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0 := by
  unfold StructPaddinggmp_div_inverse
  exact emp_to_store_align_zero

theorem undefstore_Predgmp_div_inverse_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) :
    UndefStructPredgmp_div_inverse x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 16 := by
  unfold UndefStructPredgmp_div_inverse
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "shift"))) # UINT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_uint_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "shift"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d1"))) # UINT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_uint_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d1"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 4 4
  sep_apply merge_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d0"))) # UINT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_uint_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d0"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 8 4
  sep_apply merge_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "di"))) # UINT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_uint_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "di"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 16 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 12 4
  sep_apply merge_count
  sep_apply (StructPaddinggmp_div_inverse_to_align x)
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 16) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 16 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 16 0
  sep_apply merge_count
  cancel

theorem store_Predgmp_div_inverse_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordgmp_div_inverse) :
    StructPredgmp_div_inverse x v |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 16 := by
  sep_apply (store_Predgmp_div_inverse_to_undef x v)
  exact undefstore_Predgmp_div_inverse_to_align x

noncomputable def StoreStructgmp_div_inverseAsElement [CEnv] [SacContext] [SacArchContext] [SacEndianContext] : recordElementCell where
  A := Recordgmp_div_inverse
  sizeA := 16
  cell := StructPredgmp_div_inverse
  undef_cell := UndefStructPredgmp_div_inverse
  cell_to_undef := store_Predgmp_div_inverse_to_undef
  cell_to_align := store_Predgmp_div_inverse_to_align
  undef_cell_to_align := undefstore_Predgmp_div_inverse_to_align

theorem StoreStructgmp_div_inverseAsElement_sizeA_eq [CEnv] [SacContext] [SacArchContext] [SacEndianContext] :
    (StoreStructgmp_div_inverseAsElement ).sizeA = 16 := rfl

noncomputable def Structgmp_div_inverseArray [CEnv] [SacContext] [SacArchContext] [SacEndianContext] : recordArrayFacade :=
  ⟨StoreStructgmp_div_inverseAsElement ⟩

theorem undefstore_Predgmp_div_inverse_to_uchar_full [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordgmp_div_inverse] (x : Int) :
    UndefStructPredgmp_div_inverse x |-- recordUCharArray.undef_full x 16 := by
  unfold UndefStructPredgmp_div_inverse StructPaddinggmp_div_inverse
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "shift"))) # UINT |->_) |-- recordUCharArray.undef_full (x + 0) 4 := by
    rw [CRecordLayouts.Recordgmp_div_inverse.addr_gmp_div_inverse_shift]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_uint_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d1"))) # UINT |->_) |-- recordUCharArray.undef_full (x + 4) 4 := by
    rw [CRecordLayouts.Recordgmp_div_inverse.addr_gmp_div_inverse_d1]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_uint_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d0"))) # UINT |->_) |-- recordUCharArray.undef_full (x + 8) 4 := by
    rw [CRecordLayouts.Recordgmp_div_inverse.addr_gmp_div_inverse_d0]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_uint_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 8)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "di"))) # UINT |->_) |-- recordUCharArray.undef_full (x + 12) 4 := by
    rw [CRecordLayouts.Recordgmp_div_inverse.addr_gmp_div_inverse_di]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_uint_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 12)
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
  have merge_bytes : recordUCharArray.undef_full (x + 0) 12 **
      recordUCharArray.undef_full (x + 12) 4 |--
      recordUCharArray.undef_full (x + 0) 16 := by
    simpa only [Int.add_zero] using
      recordUCharArray_merge x 12 4 (by decide) (by decide)
  sep_apply merge_bytes
  simp only [Int.add_zero]
  cancel

theorem uchar_full_to_undefstore_Predgmp_div_inverse [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordgmp_div_inverse] (x : Int) (hx : SacContext.arch.aligned 4 x) :
    recordUCharArray.undef_full x 16 |-- UndefStructPredgmp_div_inverse x := by
  unfold UndefStructPredgmp_div_inverse StructPaddinggmp_div_inverse
  have start_bytes : recordUCharArray.undef_full x 16 |--
      recordUCharArray.undef_full (x + 0) 16 := by
    simp only [Int.add_zero]
    cancel
  sep_apply start_bytes
  have split_bytes : recordUCharArray.undef_full (x + 0) 16 |--
      recordUCharArray.undef_full (x + 0) 4 **
      recordUCharArray.undef_full (x + 4) 12 := by
    simpa only [Int.add_assoc] using
      recordUCharArray_split (x + 0) 4 12 (by decide) (by decide)
  sep_apply split_bytes
  have field_align : SacContext.arch.aligned 4 (x + 0) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 0 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 0) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "shift"))) # UINT |->_) := by
    rw [CRecordLayouts.Recordgmp_div_inverse.addr_gmp_div_inverse_shift]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_uint
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0) field_align
  sep_apply field_store
  have split_bytes : recordUCharArray.undef_full (x + 4) 12 |--
      recordUCharArray.undef_full (x + 4) 4 **
      recordUCharArray.undef_full (x + 8) 8 := by
    simpa only [Int.add_assoc] using
      recordUCharArray_split (x + 4) 4 8 (by decide) (by decide)
  sep_apply split_bytes
  have field_align : SacContext.arch.aligned 4 (x + 4) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 4 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 4) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d1"))) # UINT |->_) := by
    rw [CRecordLayouts.Recordgmp_div_inverse.addr_gmp_div_inverse_d1]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_uint
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4) field_align
  sep_apply field_store
  have split_bytes : recordUCharArray.undef_full (x + 8) 8 |--
      recordUCharArray.undef_full (x + 8) 4 **
      recordUCharArray.undef_full (x + 12) 4 := by
    simpa only [Int.add_assoc] using
      recordUCharArray_split (x + 8) 4 4 (by decide) (by decide)
  sep_apply split_bytes
  have field_align : SacContext.arch.aligned 4 (x + 8) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 8 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 8) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "d0"))) # UINT |->_) := by
    rw [CRecordLayouts.Recordgmp_div_inverse.addr_gmp_div_inverse_d0]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_uint
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 8) field_align
  sep_apply field_store
  have field_align : SacContext.arch.aligned 4 (x + 12) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 12 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 12) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "gmp_div_inverse")) "di"))) # UINT |->_) := by
    rw [CRecordLayouts.Recordgmp_div_inverse.addr_gmp_div_inverse_di]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_uint
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 12) field_align
  sep_apply field_store
  cancel

-- Only address facts used by byte coverage; no sizeof or architecture is fixed.
-- Keep layout classes separate from data types such as RecordFooLayout.
class CRecordLayouts.Record__mpz_struct [CEnv] [SacArchContext] : Prop where
  lookup___mpz_struct__mp_alloc : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_alloc")) = some (x + 0)
  lookup___mpz_struct__mp_size : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_size")) = some (x + 4)
  lookup___mpz_struct__mp_d : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_d")) = some (x + 8)

theorem CRecordLayouts.Record__mpz_struct.addr___mpz_struct__mp_alloc [CEnv] [SacArchContext] [CRecordLayouts.Record__mpz_struct] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_alloc")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.Record__mpz_struct.lookup___mpz_struct__mp_alloc x)

theorem CRecordLayouts.Record__mpz_struct.addr___mpz_struct__mp_size [CEnv] [SacArchContext] [CRecordLayouts.Record__mpz_struct] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_size")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.Record__mpz_struct.lookup___mpz_struct__mp_size x)

theorem CRecordLayouts.Record__mpz_struct.addr___mpz_struct__mp_d [CEnv] [SacArchContext] [CRecordLayouts.Record__mpz_struct] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_d")) = x + 8 := eval_arrow_const_of_lookup (CRecordLayouts.Record__mpz_struct.lookup___mpz_struct__mp_d x)

instance programRecord__mpz_structLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.Record__mpz_struct := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup___mpz_struct__mp_alloc := fun x => rfl
    lookup___mpz_struct__mp_size := fun x => rfl
    lookup___mpz_struct__mp_d := fun x => rfl
  }

structure Record__mpz_struct where
  make_record___mpz_struct ::
  __mpz_struct__mp_alloc : Int
  __mpz_struct__mp_size : Int
  __mpz_struct__mp_d : Int

export Record__mpz_struct (make_record___mpz_struct __mpz_struct__mp_alloc __mpz_struct__mp_size __mpz_struct__mp_d)

def zero_record___mpz_struct : Record__mpz_struct :=
  make_record___mpz_struct (0) (0) (0)

instance : Inhabited Record__mpz_struct := ⟨zero_record___mpz_struct⟩


noncomputable def StructPadding__mpz_struct [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  emp

noncomputable def StructPred__mpz_struct [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Record__mpz_struct) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_alloc"))) # INT |-> (__mpz_struct__mp_alloc v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_size"))) # INT |-> (__mpz_struct__mp_size v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_d"))) # PTR |-> (__mpz_struct__mp_d v)) **
  (StructPadding__mpz_struct x)

noncomputable def UndefStructPred__mpz_struct [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_alloc"))) # INT |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_size"))) # INT |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_d"))) # PTR |->_) **
  (StructPadding__mpz_struct x)

def update_record___mpz_struct__mp_alloc (v : Record__mpz_struct) (new_value : Int) : Record__mpz_struct :=
  make_record___mpz_struct new_value (__mpz_struct__mp_size v) (__mpz_struct__mp_d v)

noncomputable def StructPred__mpz_struct_remainder__mp_alloc [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Record__mpz_struct) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_size"))) # INT |-> (__mpz_struct__mp_size v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_d"))) # PTR |-> (__mpz_struct__mp_d v)) **
  (StructPadding__mpz_struct x)

def update_record___mpz_struct__mp_size (v : Record__mpz_struct) (new_value : Int) : Record__mpz_struct :=
  make_record___mpz_struct (__mpz_struct__mp_alloc v) new_value (__mpz_struct__mp_d v)

noncomputable def StructPred__mpz_struct_remainder__mp_size [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Record__mpz_struct) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_alloc"))) # INT |-> (__mpz_struct__mp_alloc v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_d"))) # PTR |-> (__mpz_struct__mp_d v)) **
  (StructPadding__mpz_struct x)

def update_record___mpz_struct__mp_d (v : Record__mpz_struct) (new_value : Int) : Record__mpz_struct :=
  make_record___mpz_struct (__mpz_struct__mp_alloc v) (__mpz_struct__mp_size v) new_value

noncomputable def StructPred__mpz_struct_remainder__mp_d [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Record__mpz_struct) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_alloc"))) # INT |-> (__mpz_struct__mp_alloc v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_size"))) # INT |-> (__mpz_struct__mp_size v)) **
  (StructPadding__mpz_struct x)

theorem store_Pred__mpz_struct_to_undef [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Record__mpz_struct) :
    StructPred__mpz_struct x v |-- UndefStructPred__mpz_struct x := by
  unfold StructPred__mpz_struct UndefStructPred__mpz_struct
  apply SacContext.rules.toContext.derivable1_sepcon_mono
  ·
    apply SacContext.rules.toContext.derivable1_sepcon_mono
    ·
      apply SacContext.rules.toContext.derivable1_sepcon_mono
      ·
        exact (SimpleC.SL.StoreAux.StoreLibSig.store_int_undef_store_int (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_alloc"))) (__mpz_struct__mp_alloc v))
      · exact (SimpleC.SL.StoreAux.StoreLibSig.store_int_undef_store_int (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_size"))) (__mpz_struct__mp_size v))
    · exact (SimpleC.SL.StoreAux.StoreLibSig.store_ptr_undef_store_ptr (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_d"))) (__mpz_struct__mp_d v))
  · cancel

theorem StructPadding__mpz_struct_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) :
    StructPadding__mpz_struct x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0 := by
  unfold StructPadding__mpz_struct
  exact emp_to_store_align_zero

theorem undefstore_Pred__mpz_struct_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) :
    UndefStructPred__mpz_struct x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 := by
  unfold UndefStructPred__mpz_struct
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_alloc"))) # INT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_int_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_alloc"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_size"))) # INT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_int_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_size"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 4 4
  sep_apply merge_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_d"))) # PTR |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    simpa only [hptr] using (SimpleC.SL.StoreAux.StoreLibSig.undef_store_ptr_align (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_d"))))
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 8 4
  sep_apply merge_count
  sep_apply (StructPadding__mpz_struct_to_align x)
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 12 0
  sep_apply merge_count
  cancel

theorem store_Pred__mpz_struct_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) (v : Record__mpz_struct) :
    StructPred__mpz_struct x v |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 := by
  sep_apply (store_Pred__mpz_struct_to_undef x v)
  exact undefstore_Pred__mpz_struct_to_align hptr x

noncomputable def StoreStruct__mpz_structAsElement [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) : recordElementCell where
  A := Record__mpz_struct
  sizeA := 12
  cell := StructPred__mpz_struct
  undef_cell := UndefStructPred__mpz_struct
  cell_to_undef := store_Pred__mpz_struct_to_undef
  cell_to_align := store_Pred__mpz_struct_to_align hptr
  undef_cell_to_align := undefstore_Pred__mpz_struct_to_align hptr

theorem StoreStruct__mpz_structAsElement_sizeA_eq [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) :
    (StoreStruct__mpz_structAsElement hptr ).sizeA = 12 := rfl

noncomputable def Struct__mpz_structArray [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) : recordArrayFacade :=
  ⟨StoreStruct__mpz_structAsElement hptr ⟩

theorem undefstore_Pred__mpz_struct_to_uchar_full [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Record__mpz_struct] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) :
    UndefStructPred__mpz_struct x |-- recordUCharArray.undef_full x 12 := by
  unfold UndefStructPred__mpz_struct StructPadding__mpz_struct
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_alloc"))) # INT |->_) |-- recordUCharArray.undef_full (x + 0) 4 := by
    rw [CRecordLayouts.Record__mpz_struct.addr___mpz_struct__mp_alloc]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_int_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_size"))) # INT |->_) |-- recordUCharArray.undef_full (x + 4) 4 := by
    rw [CRecordLayouts.Record__mpz_struct.addr___mpz_struct__mp_size]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_int_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_d"))) # PTR |->_) |-- recordUCharArray.undef_full (x + 8) 4 := by
    rw [CRecordLayouts.Record__mpz_struct.addr___mpz_struct__mp_d]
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

theorem uchar_full_to_undefstore_Pred__mpz_struct [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Record__mpz_struct] (hptr : SacContext.arch.ptr_size_Z = 4) (hptrAlign : SacContext.arch.ptr_align = 4) (x : Int) (hx : SacContext.arch.aligned 4 x) :
    recordUCharArray.undef_full x 12 |-- UndefStructPred__mpz_struct x := by
  unfold UndefStructPred__mpz_struct StructPadding__mpz_struct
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
  have field_store : recordUCharArray.undef_full (x + 0) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_alloc"))) # INT |->_) := by
    rw [CRecordLayouts.Record__mpz_struct.addr___mpz_struct__mp_alloc]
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
  have field_store : recordUCharArray.undef_full (x + 4) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_size"))) # INT |->_) := by
    rw [CRecordLayouts.Record__mpz_struct.addr___mpz_struct__mp_size]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_int
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4) field_align
  sep_apply field_store
  have field_align : SacContext.arch.aligned 4 (x + 8) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 8 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 8) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "__mpz_struct")) "_mp_d"))) # PTR |->_) := by
    rw [CRecordLayouts.Record__mpz_struct.addr___mpz_struct__mp_d]
    have ptr_align : SacContext.arch.aligned SacContext.arch.ptr_align (x + 8) := by
      simpa only [hptrAlign] using field_align
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_ptr
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 8) ptr_align
  sep_apply field_store
  cancel

end SimpleC.EE.test_code_verify.gmp_def_h_program
