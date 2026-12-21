import SimpleC.SL.SeparationLogic

namespace SimpleC.EE.QCP_demos_LLM.generated.avl_def_h_program

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def ProgramLayoutFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type := fun name =>
    if name == "tree" then some 20 else
    none
  sizeof_union_type := fun name =>
    none
  sizeof_enum_type := fun name =>
    none
  sizeof_alias_type := fun name =>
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
class CRecordLayouts.Recordtree [CEnv] [SacArchContext] : Prop where
  lookup_tree_key : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "key")) = some (x + 0)
  lookup_tree_value : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "value")) = some (x + 4)
  lookup_tree_height : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "height")) = some (x + 8)
  lookup_tree_lchild : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "lchild")) = some (x + 12)
  lookup_tree_rchild : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "rchild")) = some (x + 16)

theorem CRecordLayouts.Recordtree.addr_tree_key [CEnv] [SacArchContext] [CRecordLayouts.Recordtree] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "key")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.Recordtree.lookup_tree_key x)

theorem CRecordLayouts.Recordtree.addr_tree_value [CEnv] [SacArchContext] [CRecordLayouts.Recordtree] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "value")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.Recordtree.lookup_tree_value x)

theorem CRecordLayouts.Recordtree.addr_tree_height [CEnv] [SacArchContext] [CRecordLayouts.Recordtree] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "height")) = x + 8 := eval_arrow_const_of_lookup (CRecordLayouts.Recordtree.lookup_tree_height x)

theorem CRecordLayouts.Recordtree.addr_tree_lchild [CEnv] [SacArchContext] [CRecordLayouts.Recordtree] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "lchild")) = x + 12 := eval_arrow_const_of_lookup (CRecordLayouts.Recordtree.lookup_tree_lchild x)

theorem CRecordLayouts.Recordtree.addr_tree_rchild [CEnv] [SacArchContext] [CRecordLayouts.Recordtree] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "rchild")) = x + 16 := eval_arrow_const_of_lookup (CRecordLayouts.Recordtree.lookup_tree_rchild x)

instance programRecordtreeLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.Recordtree := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_tree_key := fun x => rfl
    lookup_tree_value := fun x => rfl
    lookup_tree_height := fun x => rfl
    lookup_tree_lchild := fun x => rfl
    lookup_tree_rchild := fun x => rfl
  }

structure Recordtree where
  make_record_tree ::
  tree_key : Int
  tree_value : Int
  tree_height : Int
  tree_lchild : Int
  tree_rchild : Int

export Recordtree (make_record_tree tree_key tree_value tree_height tree_lchild tree_rchild)

def zero_record_tree : Recordtree :=
  make_record_tree (0) (0) (0) (0) (0)

instance : Inhabited Recordtree := ⟨zero_record_tree⟩


noncomputable def StructPaddingtree [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  (recordUCharArray.undef_full (x + 9) 3)

noncomputable def StructPredtree [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordtree) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "key"))) # INT |-> (tree_key v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "value"))) # INT |-> (tree_value v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "height"))) # UCHAR |-> (tree_height v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "lchild"))) # PTR |-> (tree_lchild v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "rchild"))) # PTR |-> (tree_rchild v)) **
  (StructPaddingtree x)

noncomputable def UndefStructPredtree [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "key"))) # INT |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "value"))) # INT |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "height"))) # UCHAR |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "lchild"))) # PTR |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "rchild"))) # PTR |->_) **
  (StructPaddingtree x)

def update_record_tree_key (v : Recordtree) (new_value : Int) : Recordtree :=
  make_record_tree new_value (tree_value v) (tree_height v) (tree_lchild v) (tree_rchild v)

noncomputable def StructPredtree_remainder_key [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordtree) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "value"))) # INT |-> (tree_value v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "height"))) # UCHAR |-> (tree_height v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "lchild"))) # PTR |-> (tree_lchild v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "rchild"))) # PTR |-> (tree_rchild v)) **
  (StructPaddingtree x)

def update_record_tree_value (v : Recordtree) (new_value : Int) : Recordtree :=
  make_record_tree (tree_key v) new_value (tree_height v) (tree_lchild v) (tree_rchild v)

noncomputable def StructPredtree_remainder_value [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordtree) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "key"))) # INT |-> (tree_key v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "height"))) # UCHAR |-> (tree_height v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "lchild"))) # PTR |-> (tree_lchild v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "rchild"))) # PTR |-> (tree_rchild v)) **
  (StructPaddingtree x)

def update_record_tree_height (v : Recordtree) (new_value : Int) : Recordtree :=
  make_record_tree (tree_key v) (tree_value v) new_value (tree_lchild v) (tree_rchild v)

noncomputable def StructPredtree_remainder_height [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordtree) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "key"))) # INT |-> (tree_key v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "value"))) # INT |-> (tree_value v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "lchild"))) # PTR |-> (tree_lchild v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "rchild"))) # PTR |-> (tree_rchild v)) **
  (StructPaddingtree x)

def update_record_tree_lchild (v : Recordtree) (new_value : Int) : Recordtree :=
  make_record_tree (tree_key v) (tree_value v) (tree_height v) new_value (tree_rchild v)

noncomputable def StructPredtree_remainder_lchild [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordtree) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "key"))) # INT |-> (tree_key v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "value"))) # INT |-> (tree_value v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "height"))) # UCHAR |-> (tree_height v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "rchild"))) # PTR |-> (tree_rchild v)) **
  (StructPaddingtree x)

def update_record_tree_rchild (v : Recordtree) (new_value : Int) : Recordtree :=
  make_record_tree (tree_key v) (tree_value v) (tree_height v) (tree_lchild v) new_value

noncomputable def StructPredtree_remainder_rchild [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordtree) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "key"))) # INT |-> (tree_key v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "value"))) # INT |-> (tree_value v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "height"))) # UCHAR |-> (tree_height v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "lchild"))) # PTR |-> (tree_lchild v)) **
  (StructPaddingtree x)

theorem store_Predtree_to_undef [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordtree) :
    StructPredtree x v |-- UndefStructPredtree x := by
  unfold StructPredtree UndefStructPredtree
  apply SacContext.rules.toContext.derivable1_sepcon_mono
  ·
    apply SacContext.rules.toContext.derivable1_sepcon_mono
    ·
      apply SacContext.rules.toContext.derivable1_sepcon_mono
      ·
        apply SacContext.rules.toContext.derivable1_sepcon_mono
        ·
          apply SacContext.rules.toContext.derivable1_sepcon_mono
          ·
            exact (SimpleC.SL.StoreAux.StoreLibSig.store_int_undef_store_int (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "key"))) (tree_key v))
          · exact (SimpleC.SL.StoreAux.StoreLibSig.store_int_undef_store_int (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "value"))) (tree_value v))
        · exact (SimpleC.SL.StoreAux.StoreLibSig.store_uchar_undef_store_uchar (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "height"))) (tree_height v))
      · exact (SimpleC.SL.StoreAux.StoreLibSig.store_ptr_undef_store_ptr (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "lchild"))) (tree_lchild v))
    · exact (SimpleC.SL.StoreAux.StoreLibSig.store_ptr_undef_store_ptr (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "rchild"))) (tree_rchild v))
  · cancel

theorem StructPaddingtree_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) :
    StructPaddingtree x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 3 := by
  unfold StructPaddingtree
  sep_apply (recordUCharArray_to_align (x + 9) 3)
  cancel

theorem undefstore_Predtree_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) :
    UndefStructPredtree x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 20 := by
  unfold UndefStructPredtree
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "key"))) # INT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_int_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "key"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "value"))) # INT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_int_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "value"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 4 4
  sep_apply merge_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "height"))) # UCHAR |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 1 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_uchar_align (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "height"))))
    cancel
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 1) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 9 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 8 1
  sep_apply merge_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "lchild"))) # PTR |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    simpa only [hptr] using (SimpleC.SL.StoreAux.StoreLibSig.undef_store_ptr_align (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "lchild"))))
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 9) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 13 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 9 4
  sep_apply merge_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "rchild"))) # PTR |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    simpa only [hptr] using (SimpleC.SL.StoreAux.StoreLibSig.undef_store_ptr_align (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "rchild"))))
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 13) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 17 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 13 4
  sep_apply merge_count
  sep_apply (StructPaddingtree_to_align x)
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 17) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 3) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 20 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 17 3
  sep_apply merge_count
  cancel

theorem store_Predtree_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) (v : Recordtree) :
    StructPredtree x v |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 20 := by
  sep_apply (store_Predtree_to_undef x v)
  exact undefstore_Predtree_to_align hptr x

noncomputable def StoreStructtreeAsElement [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) : recordElementCell where
  A := Recordtree
  sizeA := 20
  cell := StructPredtree
  undef_cell := UndefStructPredtree
  cell_to_undef := store_Predtree_to_undef
  cell_to_align := store_Predtree_to_align hptr
  undef_cell_to_align := undefstore_Predtree_to_align hptr

theorem StoreStructtreeAsElement_sizeA_eq [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) :
    (StoreStructtreeAsElement hptr ).sizeA = 20 := rfl

noncomputable def StructtreeArray [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) : recordArrayFacade :=
  ⟨StoreStructtreeAsElement hptr ⟩

theorem undefstore_Predtree_to_uchar_full [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordtree] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) :
    UndefStructPredtree x |-- recordUCharArray.undef_full x 20 := by
  unfold UndefStructPredtree StructPaddingtree
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "key"))) # INT |->_) |-- recordUCharArray.undef_full (x + 0) 4 := by
    rw [CRecordLayouts.Recordtree.addr_tree_key]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_int_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "value"))) # INT |->_) |-- recordUCharArray.undef_full (x + 4) 4 := by
    rw [CRecordLayouts.Recordtree.addr_tree_value]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_int_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "height"))) # UCHAR |->_) |-- recordUCharArray.undef_full (x + 8) 1 := by
    rw [CRecordLayouts.Recordtree.addr_tree_height]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_uchar_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 8)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "lchild"))) # PTR |->_) |-- recordUCharArray.undef_full (x + 12) 4 := by
    rw [CRecordLayouts.Recordtree.addr_tree_lchild]
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_ptr_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 12)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "rchild"))) # PTR |->_) |-- recordUCharArray.undef_full (x + 16) 4 := by
    rw [CRecordLayouts.Recordtree.addr_tree_rchild]
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_ptr_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 16)
  sep_apply field_bytes
  have merge_bytes : recordUCharArray.undef_full (x + 0) 4 **
      recordUCharArray.undef_full (x + 4) 4 |--
      recordUCharArray.undef_full (x + 0) 8 := by
    simpa only [Int.add_zero] using
      recordUCharArray_merge x 4 4 (by decide) (by decide)
  sep_apply merge_bytes
  have merge_bytes : recordUCharArray.undef_full (x + 0) 8 **
      recordUCharArray.undef_full (x + 8) 1 |--
      recordUCharArray.undef_full (x + 0) 9 := by
    simpa only [Int.add_zero] using
      recordUCharArray_merge x 8 1 (by decide) (by decide)
  sep_apply merge_bytes
  have merge_bytes : recordUCharArray.undef_full (x + 0) 9 **
      recordUCharArray.undef_full (x + 9) 3 |--
      recordUCharArray.undef_full (x + 0) 12 := by
    simpa only [Int.add_zero] using
      recordUCharArray_merge x 9 3 (by decide) (by decide)
  sep_apply merge_bytes
  have merge_bytes : recordUCharArray.undef_full (x + 0) 12 **
      recordUCharArray.undef_full (x + 12) 4 |--
      recordUCharArray.undef_full (x + 0) 16 := by
    simpa only [Int.add_zero] using
      recordUCharArray_merge x 12 4 (by decide) (by decide)
  sep_apply merge_bytes
  have merge_bytes : recordUCharArray.undef_full (x + 0) 16 **
      recordUCharArray.undef_full (x + 16) 4 |--
      recordUCharArray.undef_full (x + 0) 20 := by
    simpa only [Int.add_zero] using
      recordUCharArray_merge x 16 4 (by decide) (by decide)
  sep_apply merge_bytes
  simp only [Int.add_zero]
  cancel

theorem uchar_full_to_undefstore_Predtree [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordtree] (hptr : SacContext.arch.ptr_size_Z = 4) (hptrAlign : SacContext.arch.ptr_align = 4) (x : Int) (hx : SacContext.arch.aligned 4 x) :
    recordUCharArray.undef_full x 20 |-- UndefStructPredtree x := by
  unfold UndefStructPredtree StructPaddingtree
  have start_bytes : recordUCharArray.undef_full x 20 |--
      recordUCharArray.undef_full (x + 0) 20 := by
    simp only [Int.add_zero]
    cancel
  sep_apply start_bytes
  have split_bytes : recordUCharArray.undef_full (x + 0) 20 |--
      recordUCharArray.undef_full (x + 0) 4 **
      recordUCharArray.undef_full (x + 4) 16 := by
    simpa only [Int.add_assoc] using
      recordUCharArray_split (x + 0) 4 16 (by decide) (by decide)
  sep_apply split_bytes
  have field_align : SacContext.arch.aligned 4 (x + 0) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 0 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 0) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "key"))) # INT |->_) := by
    rw [CRecordLayouts.Recordtree.addr_tree_key]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_int
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0) field_align
  sep_apply field_store
  have split_bytes : recordUCharArray.undef_full (x + 4) 16 |--
      recordUCharArray.undef_full (x + 4) 4 **
      recordUCharArray.undef_full (x + 8) 12 := by
    simpa only [Int.add_assoc] using
      recordUCharArray_split (x + 4) 4 12 (by decide) (by decide)
  sep_apply split_bytes
  have field_align : SacContext.arch.aligned 4 (x + 4) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 4 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 4) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "value"))) # INT |->_) := by
    rw [CRecordLayouts.Recordtree.addr_tree_value]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_int
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4) field_align
  sep_apply field_store
  have split_bytes : recordUCharArray.undef_full (x + 8) 12 |--
      recordUCharArray.undef_full (x + 8) 1 **
      recordUCharArray.undef_full (x + 9) 11 := by
    simpa only [Int.add_assoc] using
      recordUCharArray_split (x + 8) 1 11 (by decide) (by decide)
  sep_apply split_bytes
  have field_store : recordUCharArray.undef_full (x + 8) 1 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "height"))) # UCHAR |->_) := by
    rw [CRecordLayouts.Recordtree.addr_tree_height]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_uchar
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 8)
  sep_apply field_store
  have split_bytes : recordUCharArray.undef_full (x + 9) 11 |--
      recordUCharArray.undef_full (x + 9) 3 **
      recordUCharArray.undef_full (x + 12) 8 := by
    simpa only [Int.add_assoc] using
      recordUCharArray_split (x + 9) 3 8 (by decide) (by decide)
  sep_apply split_bytes
  have split_bytes : recordUCharArray.undef_full (x + 12) 8 |--
      recordUCharArray.undef_full (x + 12) 4 **
      recordUCharArray.undef_full (x + 16) 4 := by
    simpa only [Int.add_assoc] using
      recordUCharArray_split (x + 12) 4 4 (by decide) (by decide)
  sep_apply split_bytes
  have field_align : SacContext.arch.aligned 4 (x + 12) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 12 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 12) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "lchild"))) # PTR |->_) := by
    rw [CRecordLayouts.Recordtree.addr_tree_lchild]
    have ptr_align : SacContext.arch.aligned SacContext.arch.ptr_align (x + 12) := by
      simpa only [hptrAlign] using field_align
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_ptr
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 12) ptr_align
  sep_apply field_store
  have field_align : SacContext.arch.aligned 4 (x + 16) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 16 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 16) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "tree")) "rchild"))) # PTR |->_) := by
    rw [CRecordLayouts.Recordtree.addr_tree_rchild]
    have ptr_align : SacContext.arch.aligned SacContext.arch.ptr_align (x + 16) := by
      simpa only [hptrAlign] using field_align
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_ptr
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 16) ptr_align
  sep_apply field_store
  cancel

end SimpleC.EE.QCP_demos_LLM.generated.avl_def_h_program
