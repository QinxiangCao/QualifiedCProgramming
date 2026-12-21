(** Public library interfaces: constructive defaults, shared cell laws and
    array lemmas applied directly to the ordinary scalar-store notation. *)
From Coq Require Import ZArith.
From SimpleC.SL Require Import SeparationLogic GraphLib.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac_scope.

Example default_Z : @inhabitant Z _ = 0 := eq_refl.
Example default_list (A : Type) : @inhabitant (list A) _ = nil := eq_refl.
Example default_option (A : Type) : @inhabitant (option A) _ = None := eq_refl.
Example default_product : @inhabitant (Z * bool) _ = (0, false) := eq_refl.
Example default_sum (A : Type) : @inhabitant (Z + A) _ = inl 0 := eq_refl.
Example default_function (A : Type) (a : A) : @inhabitant (A -> Z) _ a = 0 := eq_refl.
Example default_fp32 : @inhabitant fp32 _ = @Binary.B754_zero 24 128 false := eq_refl.
Example default_fp64 : @inhabitant fp64 _ = @Binary.B754_zero 53 1024 false := eq_refl.
Example default_fp128 : @inhabitant fp128 _ = @Binary.B754_zero 113 16384 false := eq_refl.
Fail Definition arbitrary_default (A : Type) : A := inhabitant.
Example explicit_list_default (d : Z) : Znth 0 nil d = d := eq_refl.
Example explicit_dictionary (A : Type) (a : A) :
    @inhabitant A {| inhabitant := a |} = a := eq_refl.
Definition IntegerAlias : Type := Z.
Example aliased_integer_default : (inhabitant : IntegerAlias) = 0 := eq_refl.
Definition OptionAlias (A : Type) : Type := option A.
Example aliased_option_default (A : Type) : (inhabitant : OptionAlias A) = None := eq_refl.

Module GraphInterfaceProbe.
Include GraphLibSig Arch32 BigEndian
  naive_C_Rules naive_C_Rules naive_C_Rules
  naive_C_Rules naive_C_Rules naive_C_Rules.
End GraphInterfaceProbe.

Module SecondArrayInterface.
Include ArrayLibSig Arch32 BigEndian naive_C_Rules naive_C_Rules naive_C_Rules.
End SecondArrayInterface.
Example shared_law_identity :
  @SecondArrayInterface.GenericRecordArray.CellLaws =
  @GenericRecordArray.CellLaws := eq_refl.

Definition laws_by_fields : GenericRecordArray.CellLaws StoreIntAsElement.sizeA
    StoreIntAsElement.cell StoreIntAsElement.undef_cell :=
  {| GenericRecordArray.laws_cell_to_undef := StoreIntAsElement.cell_to_undef;
     GenericRecordArray.laws_cell_to_align := StoreIntAsElement.cell_to_align;
     GenericRecordArray.laws_undef_cell_to_align := StoreIntAsElement.undef_cell_to_align |}.
Definition laws_by_constructor :=
  @GenericRecordArray.Build_CellLaws Z Assertion derivable1 store_align_n StoreIntAsElement.sizeA
    StoreIntAsElement.cell StoreIntAsElement.undef_cell
    StoreIntAsElement.cell_to_undef StoreIntAsElement.cell_to_align
    StoreIntAsElement.undef_cell_to_align.
Definition laws_by_pattern (laws : GenericRecordArray.CellLaws StoreIntAsElement.sizeA
    StoreIntAsElement.cell StoreIntAsElement.undef_cell) : Prop :=
  match laws with
  | @GenericRecordArray.Build_CellLaws _ _ _ _ _ _ _ _ _ _ => True
  end.
Example laws_projection : forall p a,
    StoreIntAsElement.cell p a |-- StoreIntAsElement.undef_cell p.
Proof.
  exact (GenericRecordArray.laws_cell_to_undef _ _ _ laws_by_fields).
Qed.

Example indexed_merge_interface : forall (A : Type) (P : Z -> A -> Assertion) i n a l,
  0 <= i < n -> P i a ** indexed_missing_i P i 0 n l |--
    indexed_full P n (replace_Znth i a l).
Proof.
  intros. sep_apply (indexed_missing_i_merge_to_full A P i n a l H). cancel.
Qed.
Example int_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(INT)) # Int |-> a ** IntArray.missing_i x i 0 n l |--
    IntArray.full x n (replace_Znth i a l).
Proof. intros. sep_apply (IntArray.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example int_head_notation : forall x n a l,
  IntArray.full x n (a :: l) |-- x # Int |-> a ** IntArray.seg x 1 n l.
Proof. intros. rewrite IntArray.full_unfold. cancel. Qed.

Example ptr_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(PTR)) # Ptr |-> a ** PtrArray.missing_i x i 0 n l |--
    PtrArray.full x n (replace_Znth i a l).
Proof. intros. sep_apply (PtrArray.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example ptr_split_notation : forall x i n l,
  0 <= i < n -> PtrArray.full x n l |--
    (x + i * sizeof(PTR)) # Ptr |-> Znth i l 0 ** PtrArray.missing_i x i 0 n l.
Proof. intros. sep_apply (PtrArray.full_split_to_missing_i x i n l 0 H). cancel. Qed.

Example uint_split_notation : forall x i n l,
  0 <= i < n -> UIntArray.full x n l |--
    (x + i * sizeof(UINT)) # UInt |-> Znth i l 0 ** UIntArray.missing_i x i 0 n l.
Proof. intros. sep_apply (UIntArray.full_split_to_missing_i x i n l 0 H). cancel. Qed.

Example ptr_rows_split_notation : forall x i n rows,
  0 <= i < n -> IntPtrArray2.full x n rows |--
    EX row_ptr,
      (x + i * sizeof(PTR)) # Ptr |-> row_ptr **
      IntPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil) **
      IntPtrArray2.missing_i x n i row_ptr rows.
Proof. intros. sep_apply (IntPtrArray2.full_split_to_missing_i x i n rows H). cancel. Qed.

Example ptr_rows_merge_notation : forall x i n row_ptr rows row,
  0 <= i < n ->
  (x + i * sizeof(PTR)) # Ptr |-> row_ptr **
    IntPtrArray2.ElemArray.full row_ptr (Zlength row) row **
    IntPtrArray2.missing_i x n i row_ptr rows |--
    IntPtrArray2.full x n (replace_Znth i row rows).
Proof. intros. sep_apply (IntPtrArray2.missing_i_merge_to_full x i n row_ptr rows row H). cancel. Qed.

Example ptr_merge_framed_notation : forall x i n a l P Q,
  0 <= i < n ->
  P ** ((x + i * sizeof(PTR)) # Ptr |-> a ** PtrArray.missing_i x i 0 n l) ** Q |--
    P ** PtrArray.full x n (replace_Znth i a l) ** Q.
Proof. intros. sep_apply (PtrArray.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example bool_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(BOOL)) # Bool |-> a ** BoolArray.missing_i x i 0 n l |--
    BoolArray.full x n (replace_Znth i a l).
Proof. intros. sep_apply (BoolArray.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example char_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(CHAR)) # Char |-> a ** CharArray.missing_i x i 0 n l |--
    CharArray.full x n (replace_Znth i a l).
Proof. intros. sep_apply (CharArray.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example uchar_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(UCHAR)) # UChar |-> a ** UCharArray.missing_i x i 0 n l |--
    UCharArray.full x n (replace_Znth i a l).
Proof. intros. sep_apply (UCharArray.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example short_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(SHORT)) # Short |-> a ** ShortArray.missing_i x i 0 n l |--
    ShortArray.full x n (replace_Znth i a l).
Proof. intros. sep_apply (ShortArray.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example ushort_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(USHORT)) # UShort |-> a ** UShortArray.missing_i x i 0 n l |--
    UShortArray.full x n (replace_Znth i a l).
Proof. intros. sep_apply (UShortArray.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example uint_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(UINT)) # UInt |-> a ** UIntArray.missing_i x i 0 n l |--
    UIntArray.full x n (replace_Znth i a l).
Proof. intros. sep_apply (UIntArray.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example int64_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(INT64)) # Int64 |-> a ** Int64Array.missing_i x i 0 n l |--
    Int64Array.full x n (replace_Znth i a l).
Proof. intros. sep_apply (Int64Array.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example uint64_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(UINT64)) # UInt64 |-> a ** UInt64Array.missing_i x i 0 n l |--
    UInt64Array.full x n (replace_Znth i a l).
Proof. intros. sep_apply (UInt64Array.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example int128_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(INT128)) # Int128 |-> a ** Int128Array.missing_i x i 0 n l |--
    Int128Array.full x n (replace_Znth i a l).
Proof. intros. sep_apply (Int128Array.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example uint128_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(UINT128)) # UInt128 |-> a ** UInt128Array.missing_i x i 0 n l |--
    UInt128Array.full x n (replace_Znth i a l).
Proof. intros. sep_apply (UInt128Array.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example float_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(FLOAT)) # Float |-> a ** FloatArray.missing_i x i 0 n l |--
    FloatArray.full x n (replace_Znth i a l).
Proof. intros. sep_apply (FloatArray.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example double_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(DOUBLE)) # Double |-> a ** DoubleArray.missing_i x i 0 n l |--
    DoubleArray.full x n (replace_Znth i a l).
Proof. intros. sep_apply (DoubleArray.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example longdouble_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(LONGDOUBLE)) # LongDouble |-> a ** LongDoubleArray.missing_i x i 0 n l |--
    LongDoubleArray.full x n (replace_Znth i a l).
Proof. intros. sep_apply (LongDoubleArray.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example finitefloat_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(FLOAT)) # FiniteFloat |-> a ** FiniteFloatArray.missing_i x i 0 n l |--
    FiniteFloatArray.full x n (replace_Znth i a l).
Proof. intros. sep_apply (FiniteFloatArray.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example finitedouble_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(DOUBLE)) # FiniteDouble |-> a ** FiniteDoubleArray.missing_i x i 0 n l |--
    FiniteDoubleArray.full x n (replace_Znth i a l).
Proof. intros. sep_apply (FiniteDoubleArray.missing_i_merge_to_full x i n a l H). cancel. Qed.

Example finitelongdouble_merge_notation : forall x i n a l,
  0 <= i < n ->
  (x + i * sizeof(LONGDOUBLE)) # FiniteLongDouble |-> a ** FiniteLongDoubleArray.missing_i x i 0 n l |--
    FiniteLongDoubleArray.full x n (replace_Znth i a l).
Proof. intros. sep_apply (FiniteLongDoubleArray.missing_i_merge_to_full x i n a l H). cancel. Qed.
