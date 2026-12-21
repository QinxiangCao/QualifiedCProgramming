import SimpleC.SL.SeparationLogic

namespace SimpleC.EE.LLM_bench.Data_structures.union_find.union_find_owner_c_program

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def ProgramLayoutFragment : CTypeLayoutFragmentSig where
  sizeof_struct_type := fun name =>
    if name == "union_find" then some 12 else
    none
  sizeof_union_type := fun name =>
    none
  sizeof_enum_type := fun name =>
    none
  sizeof_alias_type := fun name =>
    if name == "__uint128_t" then some 16 else
    if name == "__int128_t" then some 16 else
    if name == "union_find" then some 12 else
    none
  field_type := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "union_find" && field == "n" then some (COT_base FET_int) else
      if record == "union_find" && field == "parent" then some (COT_base FET_ptr) else
      if record == "union_find" && field == "rank" then some (COT_base FET_ptr) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "union_find" && field == "n" then some (COT_base FET_int) else
      if record == "union_find" && field == "parent" then some (COT_base FET_ptr) else
      if record == "union_find" && field == "rank" then some (COT_base FET_ptr) else
      none
    | _ => none
  field_offset := fun record_type field =>
    match record_type with
    | COT_base (FET_struct record) =>
      if record == "union_find" && field == "n" then some (0) else
      if record == "union_find" && field == "parent" then some (4) else
      if record == "union_find" && field == "rank" then some (8) else
      none
    | COT_base (FET_union record) =>
      none
    | COT_base (FET_alias record) =>
      if record == "union_find" && field == "n" then some (0) else
      if record == "union_find" && field == "parent" then some (4) else
      if record == "union_find" && field == "rank" then some (8) else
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

theorem sizeof_struct_union_find_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_struct "union_find") = some 12 := rfl

theorem field_address_struct_union_find_n_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "union_find")) "n" = some (base + 0) := rfl

theorem field_type_struct_union_find_n_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "union_find")) "n" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_struct_union_find_n_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "union_find")) "n")) = some (base + 0) := rfl

theorem field_address_struct_union_find_parent_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "union_find")) "parent" = some (base + 4) := rfl

theorem field_type_struct_union_find_parent_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "union_find")) "parent" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_union_find_parent_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "union_find")) "parent")) = some (base + 4) := rfl

theorem field_address_struct_union_find_rank_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_struct "union_find")) "rank" = some (base + 8) := rfl

theorem field_type_struct_union_find_rank_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_struct "union_find")) "rank" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_struct_union_find_rank_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_struct "union_find")) "rank")) = some (base + 8) := rfl

theorem sizeof_alias_struct_tag_union_find_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @sizeof_front_end_type? (ProgramCEnv program_variable_address program_variable_type) programABI (FET_alias "union_find") = some 12 := rfl

theorem field_address_alias_struct_tag_union_find_n_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "union_find")) "n" = some (base + 0) := rfl

theorem field_type_alias_struct_tag_union_find_n_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "union_find")) "n" = some (COT_base FET_int) := rfl

theorem eval_addr_expr_alias_struct_tag_union_find_n_1_1 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "union_find")) "n")) = some (base + 0) := rfl

theorem field_address_alias_struct_tag_union_find_parent_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "union_find")) "parent" = some (base + 4) := rfl

theorem field_type_alias_struct_tag_union_find_parent_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "union_find")) "parent" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_union_find_parent_1_2 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "union_find")) "parent")) = some (base + 4) := rfl

theorem field_address_alias_struct_tag_union_find_rank_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @field_address? (ProgramCEnv program_variable_address program_variable_type) programABI base (COT_base (FET_alias "union_find")) "rank" = some (base + 8) := rfl

theorem field_type_alias_struct_tag_union_find_rank_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) :
    @field_type? (ProgramCEnv program_variable_address program_variable_type) programABI (COT_base (FET_alias "union_find")) "rank" = some (COT_base FET_ptr) := rfl

theorem eval_addr_expr_alias_struct_tag_union_find_rank_1_3 (program_variable_address : String -> addr) (program_variable_type : String -> c_object_type) (base : addr) :
    @eval_addr_expr? (ProgramCEnv program_variable_address program_variable_type) programABI (RE_addr_of (LE_arrow_field (RE_const base (FET_alias "union_find")) "rank")) = some (base + 8) := rfl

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

-- Only address facts used by byte coverage; no sizeof or architecture is fixed.
-- Keep layout classes separate from data types such as RecordFooLayout.
class CRecordLayouts.Recordunion_find [CEnv] [SacArchContext] : Prop where
  lookup_union_find_n : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "n")) = some (x + 0)
  lookup_union_find_parent : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "parent")) = some (x + 4)
  lookup_union_find_rank : forall x : Int, eval_addr_expr? (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "rank")) = some (x + 8)

theorem CRecordLayouts.Recordunion_find.addr_union_find_n [CEnv] [SacArchContext] [CRecordLayouts.Recordunion_find] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "n")) = x + 0 := eval_arrow_const_of_lookup (CRecordLayouts.Recordunion_find.lookup_union_find_n x)

theorem CRecordLayouts.Recordunion_find.addr_union_find_parent [CEnv] [SacArchContext] [CRecordLayouts.Recordunion_find] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "parent")) = x + 4 := eval_arrow_const_of_lookup (CRecordLayouts.Recordunion_find.lookup_union_find_parent x)

theorem CRecordLayouts.Recordunion_find.addr_union_find_rank [CEnv] [SacArchContext] [CRecordLayouts.Recordunion_find] (x : Int) : eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "rank")) = x + 8 := eval_arrow_const_of_lookup (CRecordLayouts.Recordunion_find.lookup_union_find_rank x)

instance programRecordunion_findLayout (va : String -> addr) (vt : String -> c_object_type) :
    letI : CEnv := ProgramCEnv va vt
    letI : SacArchContext := programABI
    CRecordLayouts.Recordunion_find := by
  letI : CEnv := ProgramCEnv va vt
  letI : SacArchContext := programABI
  exact {
    lookup_union_find_n := fun x => rfl
    lookup_union_find_parent := fun x => rfl
    lookup_union_find_rank := fun x => rfl
  }

structure Recordunion_find where
  make_record_union_find ::
  union_find_n : Int
  union_find_parent : Int
  union_find_rank : Int

export Recordunion_find (make_record_union_find union_find_n union_find_parent union_find_rank)

def zero_record_union_find : Recordunion_find :=
  make_record_union_find (0) (0) (0)

instance : Inhabited Recordunion_find := ⟨zero_record_union_find⟩


noncomputable def StructPaddingunion_find [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  emp

noncomputable def StructPredunion_find [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordunion_find) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "n"))) # INT |-> (union_find_n v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "parent"))) # PTR |-> (union_find_parent v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "rank"))) # PTR |-> (union_find_rank v)) **
  (StructPaddingunion_find x)

noncomputable def UndefStructPredunion_find [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "n"))) # INT |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "parent"))) # PTR |->_) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "rank"))) # PTR |->_) **
  (StructPaddingunion_find x)

def update_record_union_find_n (v : Recordunion_find) (new_value : Int) : Recordunion_find :=
  make_record_union_find new_value (union_find_parent v) (union_find_rank v)

noncomputable def StructPredunion_find_remainder_n [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordunion_find) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "parent"))) # PTR |-> (union_find_parent v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "rank"))) # PTR |-> (union_find_rank v)) **
  (StructPaddingunion_find x)

def update_record_union_find_parent (v : Recordunion_find) (new_value : Int) : Recordunion_find :=
  make_record_union_find (union_find_n v) new_value (union_find_rank v)

noncomputable def StructPredunion_find_remainder_parent [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordunion_find) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "n"))) # INT |-> (union_find_n v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "rank"))) # PTR |-> (union_find_rank v)) **
  (StructPaddingunion_find x)

def update_record_union_find_rank (v : Recordunion_find) (new_value : Int) : Recordunion_find :=
  make_record_union_find (union_find_n v) (union_find_parent v) new_value

noncomputable def StructPredunion_find_remainder_rank [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordunion_find) : Assertion :=
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "n"))) # INT |-> (union_find_n v)) **
  ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "parent"))) # PTR |-> (union_find_parent v)) **
  (StructPaddingunion_find x)

theorem store_Predunion_find_to_undef [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) (v : Recordunion_find) :
    StructPredunion_find x v |-- UndefStructPredunion_find x := by
  unfold StructPredunion_find UndefStructPredunion_find
  apply SacContext.rules.toContext.derivable1_sepcon_mono
  ·
    apply SacContext.rules.toContext.derivable1_sepcon_mono
    ·
      apply SacContext.rules.toContext.derivable1_sepcon_mono
      ·
        exact (SimpleC.SL.StoreAux.StoreLibSig.store_int_undef_store_int (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "n"))) (union_find_n v))
      · exact (SimpleC.SL.StoreAux.StoreLibSig.store_ptr_undef_store_ptr (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "parent"))) (union_find_parent v))
    · exact (SimpleC.SL.StoreAux.StoreLibSig.store_ptr_undef_store_ptr (Arch := SacContext.arch) (Endian := SacContext.endian) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "rank"))) (union_find_rank v))
  · cancel

theorem StructPaddingunion_find_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (x : Int) :
    StructPaddingunion_find x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0 := by
  unfold StructPaddingunion_find
  exact emp_to_store_align_zero

theorem undefstore_Predunion_find_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) :
    UndefStructPredunion_find x |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 := by
  unfold UndefStructPredunion_find
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "n"))) # INT |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    sep_apply (SimpleC.SL.StoreAux.StoreLibSig.undef_store_int_align4 (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "n"))))
    exact SimpleC.SL.StoreAux.StoreLibSig.store_align4_to_store_align (Arch := SacContext.arch) SacContext.rules 1
  sep_apply field_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "parent"))) # PTR |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    simpa only [hptr] using (SimpleC.SL.StoreAux.StoreLibSig.undef_store_ptr_align (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "parent"))))
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 4 4
  sep_apply merge_count
  have field_count : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "rank"))) # PTR |->_) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4 := by
    simpa only [hptr] using (SimpleC.SL.StoreAux.StoreLibSig.undef_store_ptr_align (Arch := SacContext.arch) SacContext.rules (eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "rank"))))
  sep_apply field_count
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 8) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 4) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 8 4
  sep_apply merge_count
  sep_apply (StructPaddingunion_find_to_align x)
  have merge_count : (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12) ** (SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 0) |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 :=
    SimpleC.SL.StoreAux.StoreLibSig.store_align_merge (Arch := SacContext.arch) SacContext.rules 12 0
  sep_apply merge_count
  cancel

theorem store_Predunion_find_to_align [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) (v : Recordunion_find) :
    StructPredunion_find x v |-- SimpleC.SL.CommonAssertion.DerivedPredSig.store_align_n SacContext.arch SacContext.rules 12 := by
  sep_apply (store_Predunion_find_to_undef x v)
  exact undefstore_Predunion_find_to_align hptr x

noncomputable def StoreStructunion_findAsElement [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) : recordElementCell where
  A := Recordunion_find
  sizeA := 12
  cell := StructPredunion_find
  undef_cell := UndefStructPredunion_find
  cell_to_undef := store_Predunion_find_to_undef
  cell_to_align := store_Predunion_find_to_align hptr
  undef_cell_to_align := undefstore_Predunion_find_to_align hptr

theorem StoreStructunion_findAsElement_sizeA_eq [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) :
    (StoreStructunion_findAsElement hptr ).sizeA = 12 := rfl

noncomputable def Structunion_findArray [CEnv] [SacContext] [SacArchContext] [SacEndianContext] (hptr : SacContext.arch.ptr_size_Z = 4) : recordArrayFacade :=
  ⟨StoreStructunion_findAsElement hptr ⟩

theorem undefstore_Predunion_find_to_uchar_full [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordunion_find] (hptr : SacContext.arch.ptr_size_Z = 4) (x : Int) :
    UndefStructPredunion_find x |-- recordUCharArray.undef_full x 12 := by
  unfold UndefStructPredunion_find StructPaddingunion_find
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "n"))) # INT |->_) |-- recordUCharArray.undef_full (x + 0) 4 := by
    rw [CRecordLayouts.Recordunion_find.addr_union_find_n]
    exact SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_int_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 0)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "parent"))) # PTR |->_) |-- recordUCharArray.undef_full (x + 4) 4 := by
    rw [CRecordLayouts.Recordunion_find.addr_union_find_parent]
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_undef_ptr_to_uchar_full
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4)
  sep_apply field_bytes
  have field_bytes : ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "rank"))) # PTR |->_) |-- recordUCharArray.undef_full (x + 8) 4 := by
    rw [CRecordLayouts.Recordunion_find.addr_union_find_rank]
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

theorem uchar_full_to_undefstore_Predunion_find [CEnv] [SacContext] [SacArchContext] [SacEndianContext] [CRecordLayouts.Recordunion_find] (hptr : SacContext.arch.ptr_size_Z = 4) (hptrAlign : SacContext.arch.ptr_align = 4) (x : Int) (hx : SacContext.arch.aligned 4 x) :
    recordUCharArray.undef_full x 12 |-- UndefStructPredunion_find x := by
  unfold UndefStructPredunion_find StructPaddingunion_find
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
  have field_store : recordUCharArray.undef_full (x + 0) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "n"))) # INT |->_) := by
    rw [CRecordLayouts.Recordunion_find.addr_union_find_n]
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
  have field_store : recordUCharArray.undef_full (x + 4) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "parent"))) # PTR |->_) := by
    rw [CRecordLayouts.Recordunion_find.addr_union_find_parent]
    have ptr_align : SacContext.arch.aligned SacContext.arch.ptr_align (x + 4) := by
      simpa only [hptrAlign] using field_align
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_ptr
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 4) ptr_align
  sep_apply field_store
  have field_align : SacContext.arch.aligned 4 (x + 8) :=
    SimpleC.SL.ArrayLib.union_aligned_add_stride SacContext.arch 4 x 8 (by decide)
      (SimpleC.SL.ArrayLib.union_aligned_weaken SacContext.arch 4 4 x
        (by decide) (by decide) (by decide) hx) (by decide)
  have field_store : recordUCharArray.undef_full (x + 8) 4 |-- ((eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const x (FET_struct "union_find")) "rank"))) # PTR |->_) := by
    rw [CRecordLayouts.Recordunion_find.addr_union_find_rank]
    have ptr_align : SacContext.arch.aligned SacContext.arch.ptr_align (x + 8) := by
      simpa only [hptrAlign] using field_align
    simpa only [hptr] using SimpleC.SL.ArrayLib.ArrayLibSig.union_uchar_full_to_undef_ptr
      SacContext.arch SacContext.endian SacContext.rules recordDerived recordStores (x + 8) ptr_align
  sep_apply field_store
  cancel

end SimpleC.EE.LLM_bench.Data_structures.union_find.union_find_owner_c_program
