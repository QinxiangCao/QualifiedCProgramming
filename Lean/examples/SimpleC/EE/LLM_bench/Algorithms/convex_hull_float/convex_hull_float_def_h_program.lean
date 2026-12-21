import SimpleC.SL.SeparationLogic

namespace SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_def_h_program

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def ProgramLayoutFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type := fun name =>
    if name == "PointF" then some 8 else
    none
  sizeof_union_type := fun name =>
    none
  sizeof_enum_type := fun name =>
    none
  sizeof_alias_type := fun name =>
    if name == "PointF" then some 8 else
    none
  field_type := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "PointF" && field == "x" then some (COT_base FET_float) else
      if record == "PointF" && field == "y" then some (COT_base FET_float) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "PointF" && field == "x" then some (COT_base FET_float) else
      if record == "PointF" && field == "y" then some (COT_base FET_float) else
      none
    | _ => none
  field_offset := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "PointF" && field == "x" then some (0) else
      if record == "PointF" && field == "y" then some (4) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "PointF" && field == "x" then some (0) else
      if record == "PointF" && field == "y" then some (4) else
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

theorem sizeof_struct_PointF_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "PointF") = some 8 := rfl

theorem field_address_struct_PointF_x_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "PointF")) "x" = some (base + 0) := rfl

theorem field_type_struct_PointF_x_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "PointF")) "x" = some (COT_base FET_float) := rfl

theorem eval_addr_expr_struct_PointF_x_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "PointF")) "x")) = some (base + 0) := rfl

theorem field_address_struct_PointF_y_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "PointF")) "y" = some (base + 4) := rfl

theorem field_type_struct_PointF_y_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "PointF")) "y" = some (COT_base FET_float) := rfl

theorem eval_addr_expr_struct_PointF_y_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "PointF")) "y")) = some (base + 4) := rfl

theorem sizeof_alias_struct_tag_PointF_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "PointF") = some 8 := rfl

theorem field_address_alias_struct_tag_PointF_x_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "PointF")) "x" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_PointF_x_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "PointF")) "x" = some (COT_base FET_float) := rfl

theorem eval_addr_expr_alias_struct_tag_PointF_x_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "PointF")) "x")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_PointF_y_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "PointF")) "y" = some (base + 4) := rfl

theorem field_type_alias_struct_tag_PointF_y_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "PointF")) "y" = some (COT_base FET_float) := rfl

theorem eval_addr_expr_alias_struct_tag_PointF_y_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "PointF")) "y")) = some (base + 4) := rfl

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
class CRecordLayouts.RecordPointF [CEnv] [SacArchContext] : Prop where
  lookup_PointF_x : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "x")) = some (x + 0)
  lookup_PointF_y : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "y")) = some (x + 4)

theorem CRecordLayouts.RecordPointF.addr_PointF_x [CEnv] [SacArchContext] [CRecordLayouts.RecordPointF] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "x")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.RecordPointF.lookup_PointF_x x)

theorem CRecordLayouts.RecordPointF.addr_PointF_y [CEnv] [SacArchContext] [CRecordLayouts.RecordPointF] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "y")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.RecordPointF.lookup_PointF_y x)

instance programRecordPointFLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.RecordPointF := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_PointF_x := fun x => rfl
    lookup_PointF_y := fun x => rfl
  }

structure RecordPointF where
  make_record_pointf ::
  PointF_x : SimpleC.SL.FloatLib.fp32
  PointF_y : SimpleC.SL.FloatLib.fp32

export RecordPointF (make_record_pointf PointF_x PointF_y)

def zero_record_pointf : RecordPointF :=
  make_record_pointf (SimpleC.SL.FloatLib.fp32_zero) (SimpleC.SL.FloatLib.fp32_zero)

instance : Inhabited RecordPointF := ⟨zero_record_pointf⟩


noncomputable def StructPaddingPointF [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  emp

noncomputable def StructPredPointF [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : RecordPointF) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "x"))) # Float |-> (PointF_x v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "y"))) # Float |-> (PointF_y v)) **
  (StructPaddingPointF x)

noncomputable def UndefStructPredPointF [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "x"))) # Float |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "y"))) # Float |->_) **
  (StructPaddingPointF x)

def update_record_pointf_x (v : RecordPointF) (new_value : SimpleC.SL.FloatLib.fp32) : RecordPointF :=
  make_record_pointf new_value (PointF_y v)

noncomputable def StructPredPointF_remainder_x [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : RecordPointF) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "y"))) # Float |-> (PointF_y v)) **
  (StructPaddingPointF x)

def update_record_pointf_y (v : RecordPointF) (new_value : SimpleC.SL.FloatLib.fp32) : RecordPointF :=
  make_record_pointf (PointF_x v) new_value

noncomputable def StructPredPointF_remainder_y [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : RecordPointF) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "x"))) # Float |-> (PointF_x v)) **
  (StructPaddingPointF x)

theorem store_PredPointF_to_undef [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : RecordPointF) :
    StructPredPointF x v |-- UndefStructPredPointF x := by
  unfold StructPredPointF UndefStructPredPointF
  apply SacContext.rules.toContext.derivable1_sepcon_mono
  ·
    apply SacContext.rules.toContext.derivable1_sepcon_mono
    ·
      exact (SimpleC.SL.StoreAux.StoreLibSig.store_float_undef_store_float (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "x"))) (PointF_x v))
    · exact (SimpleC.SL.StoreAux.StoreLibSig.store_float_undef_store_float (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "y"))) (PointF_y v))
  · cancel

theorem StructPaddingPointF_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) :
    StructPaddingPointF x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0 := by
  unfold StructPaddingPointF
  exact emp_to_store_align_zero

theorem undefstore_PredPointF_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) :
    UndefStructPredPointF x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 := by
  unfold UndefStructPredPointF
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "x"))) # Float |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_float_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "x"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "y"))) # Float |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_float_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "y"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 4 4
  sep_apply merge_count
  sep_apply (StructPaddingPointF_to_align x)
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 8 0
  sep_apply merge_count
  cancel

theorem store_PredPointF_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : RecordPointF) :
    StructPredPointF x v |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 := by
  sep_apply (store_PredPointF_to_undef x v)
  exact undefstore_PredPointF_to_align x

noncomputable def StoreStructPointFAsElement [CEnv] [SacContext] [SacArchContext] [SacEndianContext] : recordElementCell where
  A := RecordPointF
  sizeA := 8
  cell := StructPredPointF
  undef_cell := UndefStructPredPointF
  cell_to_undef := store_PredPointF_to_undef
  cell_to_align := store_PredPointF_to_align
  undef_cell_to_align := undefstore_PredPointF_to_align

theorem StoreStructPointFAsElement_sizeA_eq [CEnv] [SacContext] [SacArchContext] [SacEndianContext] :
    (StoreStructPointFAsElement ).sizeA = 8 := rfl

noncomputable def StructPointFArray [CEnv] [SacContext] [SacArchContext] [SacEndianContext] : recordArrayFacade :=
  ⟨StoreStructPointFAsElement ⟩

theorem undefstore_PredPointF_to_uchar_full [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.RecordPointF] (x : Int) :
    UndefStructPredPointF x |-- recordUCharArray.undef_full x 8 := by
  unfold UndefStructPredPointF StructPaddingPointF
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "x"))) # Float |->_) |-- recordUCharArray.undef_full (x + 0) 4 := by
    rw [CRecordLayouts.RecordPointF.addr_PointF_x]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_float_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "y"))) # Float |->_) |-- recordUCharArray.undef_full (x + 4) 4 := by
    rw [CRecordLayouts.RecordPointF.addr_PointF_y]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_float_to_uchar_full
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

theorem uchar_full_to_undefstore_PredPointF [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.RecordPointF] (x : Int) (hx : SacContext.arch.aligned 4 x) :
    recordUCharArray.undef_full x 8 |-- UndefStructPredPointF x := by
  unfold UndefStructPredPointF StructPaddingPointF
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
  have field_store : recordUCharArray.undef_full (x + 0) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "x"))) # Float |->_) := by
    rw [CRecordLayouts.RecordPointF.addr_PointF_x]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_float
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0) field_align
  sep_apply field_store
  have field_align : SacContext.arch.aligned 4 (x + 4) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 4 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 4) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "PointF")) "y"))) # Float |->_) := by
    rw [CRecordLayouts.RecordPointF.addr_PointF_y]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_float
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4) field_align
  sep_apply field_store
  cancel

end SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_def_h_program
