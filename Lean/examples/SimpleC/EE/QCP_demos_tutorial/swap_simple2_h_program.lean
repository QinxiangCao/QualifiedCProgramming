import SimpleC.SL.SeparationLogic

namespace SimpleC.EE.QCP_demos_tutorial.swap_simple2_h_program

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def ProgramLayoutFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type := fun name =>
    if name == "int_pair" then some 8 else
    none
  sizeof_union_type := fun name =>
    none
  sizeof_enum_type := fun name =>
    none
  sizeof_alias_type := fun name =>
    if name == "int_pair" then some 8 else
    none
  field_type := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "int_pair" && field == "a" then some (COT_base FET_int) else
      if record == "int_pair" && field == "b" then some (COT_base FET_int) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "int_pair" && field == "a" then some (COT_base FET_int) else
      if record == "int_pair" && field == "b" then some (COT_base FET_int) else
      none
    | _ => none
  field_offset := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "int_pair" && field == "a" then some (0) else
      if record == "int_pair" && field == "b" then some (4) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "int_pair" && field == "a" then some (0) else
      if record == "int_pair" && field == "b" then some (4) else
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

theorem sizeof_struct_int_pair_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "int_pair") = some 8 := rfl

theorem field_address_struct_int_pair_a_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "int_pair")) "a" = some (base + 0) := rfl

theorem field_type_struct_int_pair_a_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "int_pair")) "a" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_int_pair_a_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "int_pair")) "a")) = some (base + 0) := rfl

theorem field_address_struct_int_pair_b_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "int_pair")) "b" = some (base + 4) := rfl

theorem field_type_struct_int_pair_b_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "int_pair")) "b" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_int_pair_b_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "int_pair")) "b")) = some (base + 4) := rfl

theorem sizeof_alias_struct_tag_int_pair_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "int_pair") = some 8 := rfl

theorem field_address_alias_struct_tag_int_pair_a_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "int_pair")) "a" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_int_pair_a_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "int_pair")) "a" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_int_pair_a_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "int_pair")) "a")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_int_pair_b_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "int_pair")) "b" = some (base + 4) := rfl

theorem field_type_alias_struct_tag_int_pair_b_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "int_pair")) "b" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_int_pair_b_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "int_pair")) "b")) = some (base + 4) := rfl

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
class CRecordLayouts.Recordint_pair [CEnv] [SacArchContext] : Prop where
  lookup_int_pair_a : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "a")) = some (x + 0)
  lookup_int_pair_b : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "b")) = some (x + 4)

theorem CRecordLayouts.Recordint_pair.addr_int_pair_a [CEnv] [SacArchContext] [CRecordLayouts.Recordint_pair] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "a")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.Recordint_pair.lookup_int_pair_a x)

theorem CRecordLayouts.Recordint_pair.addr_int_pair_b [CEnv] [SacArchContext] [CRecordLayouts.Recordint_pair] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "b")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.Recordint_pair.lookup_int_pair_b x)

instance programRecordint_pairLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.Recordint_pair := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_int_pair_a := fun x => rfl
    lookup_int_pair_b := fun x => rfl
  }

structure Recordint_pair where
  make_record_int_pair ::
  int_pair_a : Int
  int_pair_b : Int

export Recordint_pair (make_record_int_pair int_pair_a int_pair_b)

def zero_record_int_pair : Recordint_pair :=
  make_record_int_pair (0) (0)

instance : Inhabited Recordint_pair := ⟨zero_record_int_pair⟩


noncomputable def StructPaddingint_pair [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  emp

noncomputable def StructPredint_pair [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordint_pair) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "a"))) # INT |-> (int_pair_a v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "b"))) # INT |-> (int_pair_b v)) **
  (StructPaddingint_pair x)

noncomputable def UndefStructPredint_pair [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "a"))) # INT |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "b"))) # INT |->_) **
  (StructPaddingint_pair x)

def update_record_int_pair_a (v : Recordint_pair) (new_value : Int) : Recordint_pair :=
  make_record_int_pair new_value (int_pair_b v)

noncomputable def StructPredint_pair_remainder_a [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordint_pair) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "b"))) # INT |-> (int_pair_b v)) **
  (StructPaddingint_pair x)

def update_record_int_pair_b (v : Recordint_pair) (new_value : Int) : Recordint_pair :=
  make_record_int_pair (int_pair_a v) new_value

noncomputable def StructPredint_pair_remainder_b [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordint_pair) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "a"))) # INT |-> (int_pair_a v)) **
  (StructPaddingint_pair x)

theorem store_Predint_pair_to_undef [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordint_pair) :
    StructPredint_pair x v |-- UndefStructPredint_pair x := by
  unfold StructPredint_pair UndefStructPredint_pair
  apply SacContext.rules.toContext.derivable1_sepcon_mono
  ·
    apply SacContext.rules.toContext.derivable1_sepcon_mono
    ·
      exact (SimpleC.SL.StoreAux.StoreLibSig.store_int_undef_store_int (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "a"))) (int_pair_a v))
    · exact (SimpleC.SL.StoreAux.StoreLibSig.store_int_undef_store_int (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "b"))) (int_pair_b v))
  · cancel

theorem StructPaddingint_pair_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) :
    StructPaddingint_pair x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0 := by
  unfold StructPaddingint_pair
  exact emp_to_store_align_zero

theorem undefstore_Predint_pair_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) :
    UndefStructPredint_pair x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 := by
  unfold UndefStructPredint_pair
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "a"))) # INT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_int_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "a"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "b"))) # INT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_int_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "b"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 4 4
  sep_apply merge_count
  sep_apply (StructPaddingint_pair_to_align x)
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 8 0
  sep_apply merge_count
  cancel

theorem store_Predint_pair_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordint_pair) :
    StructPredint_pair x v |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 := by
  sep_apply (store_Predint_pair_to_undef x v)
  exact undefstore_Predint_pair_to_align x

noncomputable def StoreStructint_pairAsElement [CEnv] [SacContext] [SacArchContext] [SacEndianContext] : recordElementCell where
  A := Recordint_pair
  sizeA := 8
  cell := StructPredint_pair
  undef_cell := UndefStructPredint_pair
  cell_to_undef := store_Predint_pair_to_undef
  cell_to_align := store_Predint_pair_to_align
  undef_cell_to_align := undefstore_Predint_pair_to_align

theorem StoreStructint_pairAsElement_sizeA_eq [CEnv] [SacContext] [SacArchContext] [SacEndianContext] :
    (StoreStructint_pairAsElement ).sizeA = 8 := rfl

noncomputable def Structint_pairArray [CEnv] [SacContext] [SacArchContext] [SacEndianContext] : recordArrayFacade :=
  ⟨StoreStructint_pairAsElement ⟩

theorem undefstore_Predint_pair_to_uchar_full [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordint_pair] (x : Int) :
    UndefStructPredint_pair x |-- recordUCharArray.undef_full x 8 := by
  unfold UndefStructPredint_pair StructPaddingint_pair
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "a"))) # INT |->_) |-- recordUCharArray.undef_full (x + 0) 4 := by
    rw [CRecordLayouts.Recordint_pair.addr_int_pair_a]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_int_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "b"))) # INT |->_) |-- recordUCharArray.undef_full (x + 4) 4 := by
    rw [CRecordLayouts.Recordint_pair.addr_int_pair_b]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_int_to_uchar_full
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

theorem uchar_full_to_undefstore_Predint_pair [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordint_pair] (x : Int) (hx : SacContext.arch.aligned 4 x) :
    recordUCharArray.undef_full x 8 |-- UndefStructPredint_pair x := by
  unfold UndefStructPredint_pair StructPaddingint_pair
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
  have field_store : recordUCharArray.undef_full (x + 0) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "a"))) # INT |->_) := by
    rw [CRecordLayouts.Recordint_pair.addr_int_pair_a]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_int
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0) field_align
  sep_apply field_store
  have field_align : SacContext.arch.aligned 4 (x + 4) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 4 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 4) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "int_pair")) "b"))) # INT |->_) := by
    rw [CRecordLayouts.Recordint_pair.addr_int_pair_b]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_int
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4) field_align
  sep_apply field_store
  cancel

end SimpleC.EE.QCP_demos_tutorial.swap_simple2_h_program
