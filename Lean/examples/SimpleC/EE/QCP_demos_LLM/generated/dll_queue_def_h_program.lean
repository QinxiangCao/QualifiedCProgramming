import SimpleC.SL.SeparationLogic

namespace SimpleC.EE.QCP_demos_LLM.generated.dll_queue_def_h_program

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def ProgramLayoutFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type := fun name =>
    if name == "queue" then some 8 else
    if name == "list" then some 12 else
    none
  sizeof_union_type := fun name =>
    none
  sizeof_enum_type := fun name =>
    none
  sizeof_alias_type := fun name =>
    if name == "queue" then some 8 else
    if name == "list" then some 12 else
    none
  field_type := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "queue" && field == "head" then some (COT_base FET_ptr) else
      if record == "queue" && field == "tail" then some (COT_base FET_ptr) else
      if record == "list" && field == "data" then some (COT_base FET_int) else
      if record == "list" && field == "next" then some (COT_base FET_ptr) else
      if record == "list" && field == "prev" then some (COT_base FET_ptr) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "queue" && field == "head" then some (COT_base FET_ptr) else
      if record == "queue" && field == "tail" then some (COT_base FET_ptr) else
      if record == "list" && field == "data" then some (COT_base FET_int) else
      if record == "list" && field == "next" then some (COT_base FET_ptr) else
      if record == "list" && field == "prev" then some (COT_base FET_ptr) else
      none
    | _ => none
  field_offset := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "queue" && field == "head" then some (0) else
      if record == "queue" && field == "tail" then some (4) else
      if record == "list" && field == "data" then some (0) else
      if record == "list" && field == "next" then some (4) else
      if record == "list" && field == "prev" then some (8) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "queue" && field == "head" then some (0) else
      if record == "queue" && field == "tail" then some (4) else
      if record == "list" && field == "data" then some (0) else
      if record == "list" && field == "next" then some (4) else
      if record == "list" && field == "prev" then some (8) else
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

theorem sizeof_struct_queue_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "queue") = some 8 := rfl

theorem field_address_struct_queue_head_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "queue")) "head" = some (base + 0) := rfl

theorem field_type_struct_queue_head_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "queue")) "head" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_queue_head_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "queue")) "head")) = some (base + 0) := rfl

theorem field_address_struct_queue_tail_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "queue")) "tail" = some (base + 4) := rfl

theorem field_type_struct_queue_tail_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "queue")) "tail" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_queue_tail_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "queue")) "tail")) = some (base + 4) := rfl

theorem sizeof_alias_struct_tag_queue_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "queue") = some 8 := rfl

theorem field_address_alias_struct_tag_queue_head_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "queue")) "head" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_queue_head_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "queue")) "head" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_queue_head_2_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "queue")) "head")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_queue_tail_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "queue")) "tail" = some (base + 4) := rfl

theorem field_type_alias_struct_tag_queue_tail_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "queue")) "tail" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_queue_tail_2_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "queue")) "tail")) = some (base + 4) := rfl

theorem sizeof_struct_list_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "list") = some 12 := rfl

theorem field_address_struct_list_data_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "list")) "data" = some (base + 0) := rfl

theorem field_type_struct_list_data_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "list")) "data" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_list_data_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "list")) "data")) = some (base + 0) := rfl

theorem field_address_struct_list_next_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "list")) "next" = some (base + 4) := rfl

theorem field_type_struct_list_next_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "list")) "next" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_list_next_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "list")) "next")) = some (base + 4) := rfl

theorem field_address_struct_list_prev_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "list")) "prev" = some (base + 8) := rfl

theorem field_type_struct_list_prev_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "list")) "prev" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_list_prev_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "list")) "prev")) = some (base + 8) := rfl

theorem sizeof_alias_struct_tag_list_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "list") = some 12 := rfl

theorem field_address_alias_struct_tag_list_data_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "list")) "data" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_list_data_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "list")) "data" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_list_data_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "list")) "data")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_list_next_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "list")) "next" = some (base + 4) := rfl

theorem field_type_alias_struct_tag_list_next_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "list")) "next" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_list_next_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "list")) "next")) = some (base + 4) := rfl

theorem field_address_alias_struct_tag_list_prev_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "list")) "prev" = some (base + 8) := rfl

theorem field_type_alias_struct_tag_list_prev_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "list")) "prev" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_list_prev_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "list")) "prev")) = some (base + 8) := rfl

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
class CRecordLayouts.Recordqueue [CEnv] [SacArchContext] : Prop where
  lookup_queue_head : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "head")) = some (x + 0)
  lookup_queue_tail : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "tail")) = some (x + 4)

theorem CRecordLayouts.Recordqueue.addr_queue_head [CEnv] [SacArchContext] [CRecordLayouts.Recordqueue] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "head")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.Recordqueue.lookup_queue_head x)

theorem CRecordLayouts.Recordqueue.addr_queue_tail [CEnv] [SacArchContext] [CRecordLayouts.Recordqueue] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "tail")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.Recordqueue.lookup_queue_tail x)

instance programRecordqueueLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.Recordqueue := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_queue_head := fun x => rfl
    lookup_queue_tail := fun x => rfl
  }

structure Recordqueue where
  make_record_queue ::
  queue_head : Int
  queue_tail : Int

export Recordqueue (make_record_queue queue_head queue_tail)

def zero_record_queue : Recordqueue :=
  make_record_queue (0) (0)

instance : Inhabited Recordqueue := ⟨zero_record_queue⟩


noncomputable def StructPaddingqueue [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  emp

noncomputable def StructPredqueue [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordqueue) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "head"))) # PTR |-> (queue_head v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "tail"))) # PTR |-> (queue_tail v)) **
  (StructPaddingqueue x)

noncomputable def UndefStructPredqueue [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "head"))) # PTR |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "tail"))) # PTR |->_) **
  (StructPaddingqueue x)

def update_record_queue_head (v : Recordqueue) (new_value : Int) : Recordqueue :=
  make_record_queue new_value (queue_tail v)

noncomputable def StructPredqueue_remainder_head [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordqueue) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "tail"))) # PTR |-> (queue_tail v)) **
  (StructPaddingqueue x)

def update_record_queue_tail (v : Recordqueue) (new_value : Int) : Recordqueue :=
  make_record_queue (queue_head v) new_value

noncomputable def StructPredqueue_remainder_tail [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordqueue) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "head"))) # PTR |-> (queue_head v)) **
  (StructPaddingqueue x)

theorem store_Predqueue_to_undef [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordqueue) :
    StructPredqueue x v |-- UndefStructPredqueue x := by
  unfold StructPredqueue UndefStructPredqueue
  apply SacContext.rules.toContext.derivable1_sepcon_mono
  ·
    apply SacContext.rules.toContext.derivable1_sepcon_mono
    ·
      exact (SimpleC.SL.StoreAux.StoreLibSig.store_ptr_undef_store_ptr (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "head"))) (queue_head v))
    · exact (SimpleC.SL.StoreAux.StoreLibSig.store_ptr_undef_store_ptr (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "tail"))) (queue_tail v))
  · cancel

theorem StructPaddingqueue_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) :
    StructPaddingqueue x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0 := by
  unfold StructPaddingqueue
  exact emp_to_store_align_zero

theorem undefstore_Predqueue_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) :
    UndefStructPredqueue x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 := by
  unfold UndefStructPredqueue
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "head"))) # PTR |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    simpa only [hptr] using (SimpleC.SL.StoreAux.StoreLibSig.undef_store_ptr_align (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "head"))))
  sep_apply field_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "tail"))) # PTR |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    simpa only [hptr] using (SimpleC.SL.StoreAux.StoreLibSig.undef_store_ptr_align (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "tail"))))
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 4 4
  sep_apply merge_count
  sep_apply (StructPaddingqueue_to_align x)
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 8 0
  sep_apply merge_count
  cancel

theorem store_Predqueue_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) (v : Recordqueue) :
    StructPredqueue x v |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 := by
  sep_apply (store_Predqueue_to_undef x v)
  exact undefstore_Predqueue_to_align hptr x

noncomputable def StoreStructqueueAsElement [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) : recordElementCell where
  A := Recordqueue
  sizeA := 8
  cell := StructPredqueue
  undef_cell := UndefStructPredqueue
  cell_to_undef := store_Predqueue_to_undef
  cell_to_align := store_Predqueue_to_align hptr
  undef_cell_to_align := undefstore_Predqueue_to_align hptr

theorem StoreStructqueueAsElement_sizeA_eq [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) :
    (StoreStructqueueAsElement hptr ).sizeA = 8 := rfl

noncomputable def StructqueueArray [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) : recordArrayFacade :=
  ⟨StoreStructqueueAsElement hptr ⟩

theorem undefstore_Predqueue_to_uchar_full [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordqueue] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) :
    UndefStructPredqueue x |-- recordUCharArray.undef_full x 8 := by
  unfold UndefStructPredqueue StructPaddingqueue
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "head"))) # PTR |->_) |-- recordUCharArray.undef_full (x + 0) 4 := by
    rw [CRecordLayouts.Recordqueue.addr_queue_head]
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_ptr_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "tail"))) # PTR |->_) |-- recordUCharArray.undef_full (x + 4) 4 := by
    rw [CRecordLayouts.Recordqueue.addr_queue_tail]
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_ptr_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4)
  sep_apply field_bytes
  have merge_bytes : recordUCharArray.undef_full (x + 0) 4 **
      recordUCharArray.undef_full (x + 4) 4 |--
      recordUCharArray.undef_full (x + 0) 8 := by
    simpa only [Int.add_zero] using
      recordUCharArray_merge x 4 4 (by decide) (by decide)
  sep_apply merge_bytes
  simp only [Int.add_zero]
  cancel

theorem uchar_full_to_undefstore_Predqueue [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordqueue] (hptr : SacContext.arch.ptr_size_Z = 4) (hptrAlign : SacContext.arch.ptr_align = 4) (x : Int) (hx : SacContext.arch.aligned 4 x) :
    recordUCharArray.undef_full x 8 |-- UndefStructPredqueue x := by
  unfold UndefStructPredqueue StructPaddingqueue
  have start_bytes : recordUCharArray.undef_full x 8 |--
      recordUCharArray.undef_full (x + 0) 8 := by
    simp only [Int.add_zero]
    cancel
  sep_apply start_bytes
  have split_bytes : recordUCharArray.undef_full (x + 0) 8 |--
      recordUCharArray.undef_full (x + 0) 4 **
      recordUCharArray.undef_full (x + 4) 4 := by
    simpa only [Int.add_assoc] using
      recordUCharArray_split (x + 0) 4 4 (by decide) (by decide)
  sep_apply split_bytes
  have field_align : SacContext.arch.aligned 4 (x + 0) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 0 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 0) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "head"))) # PTR |->_) := by
    rw [CRecordLayouts.Recordqueue.addr_queue_head]
    have ptr_align : SacContext.arch.aligned SacContext.arch.ptr_align (x + 0) := by
      simpa only [hptrAlign] using field_align
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_ptr
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0) ptr_align
  sep_apply field_store
  have field_align : SacContext.arch.aligned 4 (x + 4) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 4 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 4) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "queue")) "tail"))) # PTR |->_) := by
    rw [CRecordLayouts.Recordqueue.addr_queue_tail]
    have ptr_align : SacContext.arch.aligned SacContext.arch.ptr_align (x + 4) := by
      simpa only [hptrAlign] using field_align
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_ptr
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4) ptr_align
  sep_apply field_store
  cancel

-- Only address facts used by byte coverage; no sizeof or architecture is fixed.
-- Keep layout classes separate from data types such as RecordFooLayout.
class CRecordLayouts.Recordlist [CEnv] [SacArchContext] : Prop where
  lookup_list_data : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "data")) = some (x + 0)
  lookup_list_next : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "next")) = some (x + 4)
  lookup_list_prev : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "prev")) = some (x + 8)

theorem CRecordLayouts.Recordlist.addr_list_data [CEnv] [SacArchContext] [CRecordLayouts.Recordlist] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "data")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.Recordlist.lookup_list_data x)

theorem CRecordLayouts.Recordlist.addr_list_next [CEnv] [SacArchContext] [CRecordLayouts.Recordlist] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "next")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.Recordlist.lookup_list_next x)

theorem CRecordLayouts.Recordlist.addr_list_prev [CEnv] [SacArchContext] [CRecordLayouts.Recordlist] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "prev")) = x + 8 := eval_arrow_const_of_lookup (CRecordLayouts.Recordlist.lookup_list_prev x)

instance programRecordlistLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.Recordlist := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_list_data := fun x => rfl
    lookup_list_next := fun x => rfl
    lookup_list_prev := fun x => rfl
  }

structure Recordlist where
  make_record_list ::
  list_data : Int
  list_next : Int
  list_prev : Int

export Recordlist (make_record_list list_data list_next list_prev)

def zero_record_list : Recordlist :=
  make_record_list (0) (0) (0)

instance : Inhabited Recordlist := ⟨zero_record_list⟩


noncomputable def StructPaddinglist [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  emp

noncomputable def StructPredlist [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordlist) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "data"))) # INT |-> (list_data v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "next"))) # PTR |-> (list_next v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "prev"))) # PTR |-> (list_prev v)) **
  (StructPaddinglist x)

noncomputable def UndefStructPredlist [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "data"))) # INT |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "next"))) # PTR |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "prev"))) # PTR |->_) **
  (StructPaddinglist x)

def update_record_list_data (v : Recordlist) (new_value : Int) : Recordlist :=
  make_record_list new_value (list_next v) (list_prev v)

noncomputable def StructPredlist_remainder_data [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordlist) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "next"))) # PTR |-> (list_next v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "prev"))) # PTR |-> (list_prev v)) **
  (StructPaddinglist x)

def update_record_list_next (v : Recordlist) (new_value : Int) : Recordlist :=
  make_record_list (list_data v) new_value (list_prev v)

noncomputable def StructPredlist_remainder_next [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordlist) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "data"))) # INT |-> (list_data v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "prev"))) # PTR |-> (list_prev v)) **
  (StructPaddinglist x)

def update_record_list_prev (v : Recordlist) (new_value : Int) : Recordlist :=
  make_record_list (list_data v) (list_next v) new_value

noncomputable def StructPredlist_remainder_prev [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordlist) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "data"))) # INT |-> (list_data v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "next"))) # PTR |-> (list_next v)) **
  (StructPaddinglist x)

theorem store_Predlist_to_undef [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordlist) :
    StructPredlist x v |-- UndefStructPredlist x := by
  unfold StructPredlist UndefStructPredlist
  apply SacContext.rules.toContext.derivable1_sepcon_mono
  ·
    apply SacContext.rules.toContext.derivable1_sepcon_mono
    ·
      apply SacContext.rules.toContext.derivable1_sepcon_mono
      ·
        exact (SimpleC.SL.StoreAux.StoreLibSig.store_int_undef_store_int (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "data"))) (list_data v))
      · exact (SimpleC.SL.StoreAux.StoreLibSig.store_ptr_undef_store_ptr (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "next"))) (list_next v))
    · exact (SimpleC.SL.StoreAux.StoreLibSig.store_ptr_undef_store_ptr (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "prev"))) (list_prev v))
  · cancel

theorem StructPaddinglist_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) :
    StructPaddinglist x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0 := by
  unfold StructPaddinglist
  exact emp_to_store_align_zero

theorem undefstore_Predlist_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) :
    UndefStructPredlist x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 := by
  unfold UndefStructPredlist
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "data"))) # INT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_int_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "data"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "next"))) # PTR |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    simpa only [hptr] using (SimpleC.SL.StoreAux.StoreLibSig.undef_store_ptr_align (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "next"))))
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 4 4
  sep_apply merge_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "prev"))) # PTR |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    simpa only [hptr] using (SimpleC.SL.StoreAux.StoreLibSig.undef_store_ptr_align (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "prev"))))
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 8 4
  sep_apply merge_count
  sep_apply (StructPaddinglist_to_align x)
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 12 0
  sep_apply merge_count
  cancel

theorem store_Predlist_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) (v : Recordlist) :
    StructPredlist x v |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 := by
  sep_apply (store_Predlist_to_undef x v)
  exact undefstore_Predlist_to_align hptr x

noncomputable def StoreStructlistAsElement [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) : recordElementCell where
  A := Recordlist
  sizeA := 12
  cell := StructPredlist
  undef_cell := UndefStructPredlist
  cell_to_undef := store_Predlist_to_undef
  cell_to_align := store_Predlist_to_align hptr
  undef_cell_to_align := undefstore_Predlist_to_align hptr

theorem StoreStructlistAsElement_sizeA_eq [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) :
    (StoreStructlistAsElement hptr ).sizeA = 12 := rfl

noncomputable def StructlistArray [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) : recordArrayFacade :=
  ⟨StoreStructlistAsElement hptr ⟩

theorem undefstore_Predlist_to_uchar_full [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordlist] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) :
    UndefStructPredlist x |-- recordUCharArray.undef_full x 12 := by
  unfold UndefStructPredlist StructPaddinglist
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "data"))) # INT |->_) |-- recordUCharArray.undef_full (x + 0) 4 := by
    rw [CRecordLayouts.Recordlist.addr_list_data]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_int_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "next"))) # PTR |->_) |-- recordUCharArray.undef_full (x + 4) 4 := by
    rw [CRecordLayouts.Recordlist.addr_list_next]
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_ptr_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "prev"))) # PTR |->_) |-- recordUCharArray.undef_full (x + 8) 4 := by
    rw [CRecordLayouts.Recordlist.addr_list_prev]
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

theorem uchar_full_to_undefstore_Predlist [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordlist] (hptr : SacContext.arch.ptr_size_Z = 4) (hptrAlign : SacContext.arch.ptr_align = 4) (x : Int) (hx : SacContext.arch.aligned 4 x) :
    recordUCharArray.undef_full x 12 |-- UndefStructPredlist x := by
  unfold UndefStructPredlist StructPaddinglist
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
  have field_store : recordUCharArray.undef_full (x + 0) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "data"))) # INT |->_) := by
    rw [CRecordLayouts.Recordlist.addr_list_data]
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
  have field_store : recordUCharArray.undef_full (x + 4) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "next"))) # PTR |->_) := by
    rw [CRecordLayouts.Recordlist.addr_list_next]
    have ptr_align : SacContext.arch.aligned SacContext.arch.ptr_align (x + 4) := by
      simpa only [hptrAlign] using field_align
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_ptr
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4) ptr_align
  sep_apply field_store
  have field_align : SacContext.arch.aligned 4 (x + 8) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 8 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 8) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "list")) "prev"))) # PTR |->_) := by
    rw [CRecordLayouts.Recordlist.addr_list_prev]
    have ptr_align : SacContext.arch.aligned SacContext.arch.ptr_align (x + 8) := by
      simpa only [hptrAlign] using field_align
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_ptr
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 8) ptr_align
  sep_apply field_store
  cancel

end SimpleC.EE.QCP_demos_LLM.generated.dll_queue_def_h_program
