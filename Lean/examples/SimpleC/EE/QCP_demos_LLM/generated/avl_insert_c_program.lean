import SimpleC.SL.SeparationLogic

import SimpleC.EE.QCP_demos_LLM.generated.avl_def_h_program
namespace SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

open SimpleC.EE.QCP_demos_LLM.generated.avl_def_h_program
def ProgramLayoutFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type := fun name =>
    if name == "tree" then some 20 else
    none
  sizeof_union_type := fun name =>
    none
  sizeof_enum_type := fun name =>
    none
  sizeof_alias_type := fun name =>
    if name == "__uint128_t" then some 16 else
    if name == "__int128_t" then some 16 else
    if name == "tree" then some 20 else
    none
  field_type := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "tree" && field == "key" then some (COT_base FET_int) else
      if record == "tree" && field == "value" then some (COT_base FET_int) else
      if record == "tree" && field == "height" then some (COT_base FET_uchar) else
      if record == "tree" && field == "lchild" then some (COT_base FET_ptr) else
      if record == "tree" && field == "rchild" then some (COT_base FET_ptr) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "tree" && field == "key" then some (COT_base FET_int) else
      if record == "tree" && field == "value" then some (COT_base FET_int) else
      if record == "tree" && field == "height" then some (COT_base FET_uchar) else
      if record == "tree" && field == "lchild" then some (COT_base FET_ptr) else
      if record == "tree" && field == "rchild" then some (COT_base FET_ptr) else
      none
    | _ => none
  field_offset := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "tree" && field == "key" then some (0) else
      if record == "tree" && field == "value" then some (4) else
      if record == "tree" && field == "height" then some (8) else
      if record == "tree" && field == "lchild" then some (12) else
      if record == "tree" && field == "rchild" then some (16) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "tree" && field == "key" then some (0) else
      if record == "tree" && field == "value" then some (4) else
      if record == "tree" && field == "height" then some (8) else
      if record == "tree" && field == "lchild" then some (12) else
      if record == "tree" && field == "rchild" then some (16) else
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

theorem sizeof_struct_tree_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "tree") = some 20 := rfl

theorem field_address_struct_tree_key_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "tree")) "key" = some (base + 0) := rfl

theorem field_type_struct_tree_key_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "tree")) "key" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_tree_key_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "tree")) "key")) = some (base + 0) := rfl

theorem field_address_struct_tree_value_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "tree")) "value" = some (base + 4) := rfl

theorem field_type_struct_tree_value_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "tree")) "value" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_tree_value_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "tree")) "value")) = some (base + 4) := rfl

theorem field_address_struct_tree_height_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "tree")) "height" = some (base + 8) := rfl

theorem field_type_struct_tree_height_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "tree")) "height" = some (COT_base FET_uchar) := rfl

theorem eval_addr_expr_struct_tree_height_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "tree")) "height")) = some (base + 8) := rfl

theorem field_address_struct_tree_lchild_1_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "tree")) "lchild" = some (base + 12) := rfl

theorem field_type_struct_tree_lchild_1_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "tree")) "lchild" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_tree_lchild_1_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "tree")) "lchild")) = some (base + 12) := rfl

theorem field_address_struct_tree_rchild_1_5 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "tree")) "rchild" = some (base + 16) := rfl

theorem field_type_struct_tree_rchild_1_5 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "tree")) "rchild" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_tree_rchild_1_5 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "tree")) "rchild")) = some (base + 16) := rfl

theorem sizeof_alias_struct_tag_tree_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "tree") = some 20 := rfl

theorem field_address_alias_struct_tag_tree_key_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "tree")) "key" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_tree_key_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "tree")) "key" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_tree_key_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "tree")) "key")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_tree_value_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "tree")) "value" = some (base + 4) := rfl

theorem field_type_alias_struct_tag_tree_value_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "tree")) "value" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_tree_value_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "tree")) "value")) = some (base + 4) := rfl

theorem field_address_alias_struct_tag_tree_height_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "tree")) "height" = some (base + 8) := rfl

theorem field_type_alias_struct_tag_tree_height_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "tree")) "height" = some (COT_base FET_uchar) := rfl

theorem eval_addr_expr_alias_struct_tag_tree_height_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "tree")) "height")) = some (base + 8) := rfl

theorem field_address_alias_struct_tag_tree_lchild_1_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "tree")) "lchild" = some (base + 12) := rfl

theorem field_type_alias_struct_tag_tree_lchild_1_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "tree")) "lchild" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_tree_lchild_1_4 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "tree")) "lchild")) = some (base + 12) := rfl

theorem field_address_alias_struct_tag_tree_rchild_1_5 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "tree")) "rchild" = some (base + 16) := rfl

theorem field_type_alias_struct_tag_tree_rchild_1_5 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "tree")) "rchild" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_tree_rchild_1_5 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "tree")) "rchild")) = some (base + 16) := rfl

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


instance programRecordtreeLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    SimpleC.EE.QCP_demos_LLM.generated.avl_def_h_program.CRecordLayouts.Recordtree := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_tree_key := fun x => rfl
    lookup_tree_value := fun x => rfl
    lookup_tree_height := fun x => rfl
    lookup_tree_lchild := fun x => rfl
    lookup_tree_rchild := fun x => rfl
  }

end SimpleC.EE.QCP_demos_LLM.generated.avl_insert_c_program
