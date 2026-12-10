import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.test_code_verify.gmp_array_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.create_matrix_gmp_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes
open SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.test_code_verify.gmp_model SimpleC.EE.test_code_verify.gmp_array_model
open scoped SimpleC SimpleC.SL.SAC CoqZ

local instance : SacContext := ⟨naive_C_Rules⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

private noncomputable abbrev charArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray
private noncomputable abbrev charArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray2
private noncomputable abbrev charArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharArray3
private noncomputable abbrev charPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).CharPtrArray2
private noncomputable abbrev ucharArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray
private noncomputable abbrev ucharArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray2
private noncomputable abbrev ucharArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharArray3
private noncomputable abbrev ucharPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UCharPtrArray2
private noncomputable abbrev shortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray
private noncomputable abbrev shortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray2
private noncomputable abbrev shortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortArray3
private noncomputable abbrev shortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).ShortPtrArray2
private noncomputable abbrev ushortArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray
private noncomputable abbrev ushortArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray2
private noncomputable abbrev ushortArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortArray3
private noncomputable abbrev ushortPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UShortPtrArray2
private noncomputable abbrev intArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray
private noncomputable abbrev intArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray2
private noncomputable abbrev intArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntArray3
private noncomputable abbrev intPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).IntPtrArray2
private noncomputable abbrev uintArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray
private noncomputable abbrev uintArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray2
private noncomputable abbrev uintArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntArray3
private noncomputable abbrev uintPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UIntPtrArray2
private noncomputable abbrev int64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array
private noncomputable abbrev int64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array2
private noncomputable abbrev int64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64Array3
private noncomputable abbrev int64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int64PtrArray2
private noncomputable abbrev uint64Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array
private noncomputable abbrev uint64Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array2
private noncomputable abbrev uint64Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64Array3
private noncomputable abbrev uint64PtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt64PtrArray2
private noncomputable abbrev boolArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray
private noncomputable abbrev boolArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray2
private noncomputable abbrev boolArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).BoolArray3
private noncomputable abbrev int128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array
private noncomputable abbrev int128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array2
private noncomputable abbrev int128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).Int128Array3
private noncomputable abbrev uint128Array := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array
private noncomputable abbrev uint128Array2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array2
private noncomputable abbrev uint128Array3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).UInt128Array3
private noncomputable abbrev floatArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray
private noncomputable abbrev floatArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray2
private noncomputable abbrev floatArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).FloatArray3
private noncomputable abbrev doubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray
private noncomputable abbrev doubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray2
private noncomputable abbrev doubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).DoubleArray3
private noncomputable abbrev longDoubleArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray
private noncomputable abbrev longDoubleArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).LongDoubleArray3
private noncomputable abbrev ptrArray := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray
private noncomputable abbrev ptrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray2
private noncomputable abbrev ptrArray3 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrArray3
private noncomputable abbrev ptrPtrArray2 := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).PtrPtrArray2
private noncomputable abbrev store_string := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_string

private noncomputable abbrev store_stringLit := ({ naive_C_Rules with Arch := SacContext.arch, Endian := SacContext.endian } : AggregateRules).store_stringLit

noncomputable def create_matrix_gmp_safety_wit_1 : Prop :=
  forall (row_count : Int) (column_count : Int) (rows : Int) (cols : Int) ,
forall (PreH1 : (rows = row_count)) (PreH2 : (cols = column_count)) (PreH3 : ((0 : Int) <= rows)) (PreH4 : (rows <= INT_MAX)) (PreH5 : ((0 : Int) <= cols)) (PreH6 : (cols <= INT_MAX)) (PreH7 : ((rows * cols) <= INT_MAX)) (PreH8 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) ,
  ((( &( "count" ) )) # Int |->_)
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
|--
  “ ((rows * cols) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rows * cols)) ”

noncomputable def create_matrix_gmp_safety_wit_2 : Prop :=
  forall (row_count : Int) (column_count : Int) (rows : Int) (cols : Int) ,
forall (PreH1 : (rows = row_count)) (PreH2 : (cols = column_count)) (PreH3 : ((0 : Int) <= rows)) (PreH4 : (rows <= INT_MAX)) (PreH5 : ((0 : Int) <= cols)) (PreH6 : (cols <= INT_MAX)) (PreH7 : ((rows * cols) <= INT_MAX)) (PreH8 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) ,
  ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def create_matrix_gmp_safety_wit_3 : Prop :=
  forall (row_count : Int) (column_count : Int) (rows : Int) (cols : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : (rows = row_count)) (PreH3 : (cols = column_count)) (PreH4 : ((0 : Int) <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : ((0 : Int) <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols) <= INT_MAX)) (PreH9 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) ,
  ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def create_matrix_gmp_safety_wit_4 : Prop :=
  forall (row_count : Int) (column_count : Int) (rows : Int) (cols : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((rows * cols) ≠ (0 : Int))) (PreH3 : (rows = row_count)) (PreH4 : (cols = column_count)) (PreH5 : ((0 : Int) <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : ((0 : Int) <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols) <= INT_MAX)) (PreH10 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (mpz_raw_range retval (0 : Int) (Z.quot (unsigned_last_nbits (((rows * cols) * sizeof(struct "__mpz_struct"))) (32)) mpz_sizeof))
  ** ((( &( "matrix" ) )) # Ptr |-> (retval))
  ** ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def create_matrix_gmp_safety_wit_5 : Prop :=
  forall (row_count : Int) (column_count : Int) (entries : (List Int)) (count : Int) (matrix : Int) (i : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (count = (row_count * column_count))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH6 : (matrix ≠ (0 : Int))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Int) (entries)) = i)) (PreH10 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < i)) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) ,
  (store_Z (matrix + (i * sizeof(struct "__mpz_struct"))) (0 : Int))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (mpz_raw_range matrix (i + 1) count)
  ** ((( &( "rows" ) )) # Int |-> (row_count))
  ** ((( &( "cols" ) )) # Int |-> (column_count))
  ** (mpz_array matrix i entries)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def create_matrix_gmp_safety_wit_6 : Prop :=
  forall (row_count : Int) (column_count : Int) (entries : (List Int)) (count : Int) (matrix : Int) (i : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (count = (row_count * column_count))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH6 : (matrix ≠ (0 : Int))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Int) (entries)) = i)) (PreH10 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < i)) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) ,
  (store_Z (matrix + (i * sizeof(struct "__mpz_struct"))) (0 : Int))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (mpz_raw_range matrix (i + 1) count)
  ** ((( &( "rows" ) )) # Int |-> (row_count))
  ** ((( &( "cols" ) )) # Int |-> (column_count))
  ** (mpz_array matrix i entries)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def create_matrix_gmp_entail_wit_1 : Prop :=
  (
forall (row_count : Int) (column_count : Int) (rows : Int) (cols : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((rows * cols) ≠ (0 : Int))) (PreH3 : (rows = row_count)) (PreH4 : (cols = column_count)) (PreH5 : ((0 : Int) <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : ((0 : Int) <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols) <= INT_MAX)) (PreH10 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) ,
  (mpz_raw_range retval (0 : Int) (Z.quot (unsigned_last_nbits (((rows * cols) * sizeof(struct "__mpz_struct"))) (32)) mpz_sizeof))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
|--
  EX entries : (List Int),
  “ ((rows * cols) = (row_count * column_count)) ” &&
  “ ((0 : Int) < (rows * cols)) ” &&
  “ ((rows * cols) <= INT_MAX) ” &&
  “ (((rows * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (rows * cols)) ” &&
  “ (((@Zlength Int) (entries)) = (0 : Int)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (0 : Int))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ”
  &&  ((( &( "rows" ) )) # Int |-> (row_count))
  ** ((( &( "cols" ) )) # Int |-> (column_count))
  ** (mpz_array retval (0 : Int) entries)
  ** (mpz_raw_range retval (0 : Int) (rows * cols))
) ∨
(
forall (row_count : Int) (column_count : Int) (rows : Int) (cols : Int) (retval : Int) ,
forall (PreH1 : (retval ≠ (0 : Int))) (PreH2 : ((rows * cols) ≠ (0 : Int))) (PreH3 : (rows = row_count)) (PreH4 : (cols = column_count)) (PreH5 : ((0 : Int) <= rows)) (PreH6 : (rows <= INT_MAX)) (PreH7 : ((0 : Int) <= cols)) (PreH8 : (cols <= INT_MAX)) (PreH9 : ((rows * cols) <= INT_MAX)) (PreH10 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) ,
  (mpz_raw_range retval (0 : Int) (Z.quot (unsigned_last_nbits (((rows * cols) * sizeof(struct "__mpz_struct"))) (32)) mpz_sizeof))
|--
  EX entries : (List Int),
  “ (cols = column_count) ” &&
  “ (rows = row_count) ” &&
  “ ((rows * cols) = (row_count * column_count)) ” &&
  “ ((0 : Int) < (rows * cols)) ” &&
  “ ((rows * cols) <= INT_MAX) ” &&
  “ (((rows * cols) * mpz_sizeof) <= UINT_MAX) ” &&
  “ (retval ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (rows * cols)) ” &&
  “ (((@Zlength Int) (entries)) = (0 : Int)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (0 : Int))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ”
  &&  (mpz_array retval (0 : Int) entries)
  ** (mpz_raw_range retval (0 : Int) (rows * cols))
)

noncomputable def create_matrix_gmp_entail_wit_2 : Prop :=
  (
forall (row_count : Int) (column_count : Int) (entries : (List Int)) (count : Int) (matrix : Int) (i : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (count = (row_count * column_count))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH6 : (matrix ≠ (0 : Int))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Int) (entries)) = i)) (PreH10 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < i)) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) ,
  (store_Z (matrix + (i * sizeof(struct "__mpz_struct"))) (0 : Int))
  ** (mpz_raw_range matrix (i + 1) count)
  ** (mpz_array matrix i entries)
|--
  EX entries_2 : (List Int),
  “ (count = (row_count * column_count)) ” &&
  “ ((0 : Int) < count) ” &&
  “ (count <= INT_MAX) ” &&
  “ ((count * mpz_sizeof) <= UINT_MAX) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= count) ” &&
  “ (((@Zlength Int) (entries_2)) = (i + 1)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (i + 1))) -> (((@Znth Int) (index) (entries_2) ((0 : Int))) = (0 : Int))) ”
  &&  (mpz_array matrix (i + 1) entries_2)
  ** (mpz_raw_range matrix (i + 1) count)
) ∨
(
forall (row_count : Int) (column_count : Int) (entries : (List Int)) (count : Int) (matrix : Int) (i : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (count = (row_count * column_count))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH6 : (matrix ≠ (0 : Int))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Int) (entries)) = i)) (PreH10 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < i)) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) ,
  (store_Z (matrix + (i * sizeof(struct "__mpz_struct"))) (0 : Int))
  ** (mpz_raw_range matrix (i + 1) count)
  ** (mpz_array matrix i entries)
|--
  EX entries_2 : (List Int),
  “ (count = (row_count * column_count)) ” &&
  “ ((0 : Int) < count) ” &&
  “ (count <= INT_MAX) ” &&
  “ ((count * mpz_sizeof) <= UINT_MAX) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= count) ” &&
  “ (((@Zlength Int) (entries_2)) = (i + 1)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (i + 1))) -> (((@Znth Int) (index) (entries_2) ((0 : Int))) = (0 : Int))) ”
  &&  (mpz_array matrix (i + 1) entries_2)
  ** (mpz_raw_range matrix (i + 1) count)
)

noncomputable def create_matrix_gmp_return_wit_1 : Prop :=
  (
forall (row_count : Int) (column_count : Int) (entries : (List Int)) (count : Int) (matrix : Int) (i : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (count = (row_count * column_count))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH6 : (matrix ≠ (0 : Int))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Int) (entries)) = i)) (PreH10 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < i)) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) ,
  (mpz_array matrix i entries)
  ** (mpz_raw_range matrix i count)
|--
  EX entries_2 : (List Int),
  “ ((row_count * column_count) > (0 : Int)) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (entries_2)) = (row_count * column_count)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (row_count * column_count))) -> (((@Znth Int) (index) (entries_2) ((0 : Int))) = (0 : Int))) ”
  &&  (mpz_array matrix (row_count * column_count) entries_2)
) ∨
(
forall (row_count : Int) (column_count : Int) (entries : (List Int)) (count : Int) (matrix : Int) (i : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : (count = (row_count * column_count))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH6 : (matrix ≠ (0 : Int))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Int) (entries)) = i)) (PreH10 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < i)) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) ,
  (mpz_array matrix i entries)
  ** (mpz_raw_range matrix i count)
|--
  EX entries_2 : (List Int),
  “ ((row_count * column_count) > (0 : Int)) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ (((@Zlength Int) (entries_2)) = (row_count * column_count)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (row_count * column_count))) -> (((@Znth Int) (index) (entries_2) ((0 : Int))) = (0 : Int))) ”
  &&  (mpz_array matrix (row_count * column_count) entries_2)
)

noncomputable def create_matrix_gmp_return_wit_2 : Prop :=
  (
forall (row_count : Int) (column_count : Int) (rows : Int) (cols : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : (rows = row_count)) (PreH3 : (cols = column_count)) (PreH4 : ((0 : Int) <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : ((0 : Int) <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols) <= INT_MAX)) (PreH9 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) ,
  TT && emp 
|--
  EX entries : (List Int),
  “ ((row_count * column_count) = (0 : Int)) ” &&
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (((@Zlength Int) (entries)) = (row_count * column_count)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (row_count * column_count))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ”
  &&  (mpz_array (0 : Int) (row_count * column_count) entries)
) ∨
(
forall (row_count : Int) (column_count : Int) (rows : Int) (cols : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : (rows = row_count)) (PreH3 : (cols = column_count)) (PreH4 : ((0 : Int) <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : ((0 : Int) <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols) <= INT_MAX)) (PreH9 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) ,
  TT && emp 
|--
  EX entries : (List Int),
  “ ((row_count * column_count) = (0 : Int)) ” &&
  “ (((@Zlength Int) (entries)) = (row_count * column_count)) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < (row_count * column_count))) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ”
  &&  (mpz_array (0 : Int) (row_count * column_count) entries)
)

noncomputable def create_matrix_gmp_partial_solve_wit_1_pure : Prop :=
  (
forall (row_count : Int) (column_count : Int) (rows : Int) (cols : Int) ,
forall (PreH1 : ((rows * cols) ≠ (0 : Int))) (PreH2 : (rows = row_count)) (PreH3 : (cols = column_count)) (PreH4 : ((0 : Int) <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : ((0 : Int) <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols) <= INT_MAX)) (PreH9 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) ,
  ((( &( "matrix" ) )) # Ptr |->_)
  ** ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
|--
  “ ((Z.rem (unsigned_last_nbits (((row_count * column_count) * sizeof(struct "__mpz_struct"))) (32)) mpz_sizeof) = (0 : Int)) ” &&
  “ ((unsigned_last_nbits (((row_count * column_count) * sizeof(struct "__mpz_struct"))) (32)) <= UINT_MAX) ” &&
  “ ((0 : Int) < (unsigned_last_nbits (((row_count * column_count) * sizeof(struct "__mpz_struct"))) (32))) ” &&
  “ ((0 : Int) < mpz_sizeof) ”
) ∨
(
forall (row_count : Int) (column_count : Int) (rows : Int) (cols : Int) ,
forall (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols) >= INT_MIN)) (PreH4 : ((rows * cols) ≠ (0 : Int))) (PreH5 : (rows = row_count)) (PreH6 : (cols = column_count)) (PreH7 : ((0 : Int) <= rows)) (PreH8 : (rows <= INT_MAX)) (PreH9 : ((0 : Int) <= cols)) (PreH10 : (cols <= INT_MAX)) (PreH11 : ((rows * cols) <= INT_MAX)) (PreH12 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) ,
  ((( &( "matrix" ) )) # Ptr |->_)
  ** ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
|--
  “ ((0 : Int) < mpz_sizeof) ” &&
  “ ((0 : Int) < (unsigned_last_nbits (((row_count * column_count) * sizeof(struct "__mpz_struct"))) (32))) ” &&
  “ ((unsigned_last_nbits (((row_count * column_count) * sizeof(struct "__mpz_struct"))) (32)) <= UINT_MAX) ” &&
  “ ((Z.rem (unsigned_last_nbits (((row_count * column_count) * sizeof(struct "__mpz_struct"))) (32)) mpz_sizeof) = (0 : Int)) ”
)

noncomputable def create_matrix_gmp_partial_solve_wit_1_pure_split_goal_1 : Prop :=
  forall (row_count : Int) (column_count : Int) (rows : Int) (cols : Int) ,
forall (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols) >= INT_MIN)) (PreH4 : ((rows * cols) ≠ (0 : Int))) (PreH5 : (rows = row_count)) (PreH6 : (cols = column_count)) (PreH7 : ((0 : Int) <= rows)) (PreH8 : (rows <= INT_MAX)) (PreH9 : ((0 : Int) <= cols)) (PreH10 : (cols <= INT_MAX)) (PreH11 : ((rows * cols) <= INT_MAX)) (PreH12 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) ,
  ((( &( "matrix" ) )) # Ptr |->_)
  ** ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
|--
  “ ((0 : Int) < mpz_sizeof) ”

noncomputable def create_matrix_gmp_partial_solve_wit_1_pure_split_goal_2 : Prop :=
  forall (row_count : Int) (column_count : Int) (rows : Int) (cols : Int) ,
forall (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols) >= INT_MIN)) (PreH4 : ((rows * cols) ≠ (0 : Int))) (PreH5 : (rows = row_count)) (PreH6 : (cols = column_count)) (PreH7 : ((0 : Int) <= rows)) (PreH8 : (rows <= INT_MAX)) (PreH9 : ((0 : Int) <= cols)) (PreH10 : (cols <= INT_MAX)) (PreH11 : ((rows * cols) <= INT_MAX)) (PreH12 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) ,
  ((( &( "matrix" ) )) # Ptr |->_)
  ** ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
|--
  “ ((0 : Int) < (unsigned_last_nbits (((row_count * column_count) * sizeof(struct "__mpz_struct"))) (32))) ”

noncomputable def create_matrix_gmp_partial_solve_wit_1_pure_split_goal_3 : Prop :=
  forall (row_count : Int) (column_count : Int) (rows : Int) (cols : Int) ,
forall (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols) >= INT_MIN)) (PreH4 : ((rows * cols) ≠ (0 : Int))) (PreH5 : (rows = row_count)) (PreH6 : (cols = column_count)) (PreH7 : ((0 : Int) <= rows)) (PreH8 : (rows <= INT_MAX)) (PreH9 : ((0 : Int) <= cols)) (PreH10 : (cols <= INT_MAX)) (PreH11 : ((rows * cols) <= INT_MAX)) (PreH12 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) ,
  ((( &( "matrix" ) )) # Ptr |->_)
  ** ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
|--
  “ ((unsigned_last_nbits (((row_count * column_count) * sizeof(struct "__mpz_struct"))) (32)) <= UINT_MAX) ”

noncomputable def create_matrix_gmp_partial_solve_wit_1_pure_split_goal_4 : Prop :=
  forall (row_count : Int) (column_count : Int) (rows : Int) (cols : Int) ,
forall (PreH1 : (cols >= INT_MIN)) (PreH2 : (rows >= INT_MIN)) (PreH3 : ((rows * cols) >= INT_MIN)) (PreH4 : ((rows * cols) ≠ (0 : Int))) (PreH5 : (rows = row_count)) (PreH6 : (cols = column_count)) (PreH7 : ((0 : Int) <= rows)) (PreH8 : (rows <= INT_MAX)) (PreH9 : ((0 : Int) <= cols)) (PreH10 : (cols <= INT_MAX)) (PreH11 : ((rows * cols) <= INT_MAX)) (PreH12 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) ,
  ((( &( "matrix" ) )) # Ptr |->_)
  ** ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
|--
  “ ((Z.rem (unsigned_last_nbits (((row_count * column_count) * sizeof(struct "__mpz_struct"))) (32)) mpz_sizeof) = (0 : Int)) ”

noncomputable def create_matrix_gmp_partial_solve_wit_1_aux : Prop :=
  forall (row_count : Int) (column_count : Int) (rows : Int) (cols : Int) ,
forall (PreH1 : ((rows * cols) ≠ (0 : Int))) (PreH2 : (rows = row_count)) (PreH3 : (cols = column_count)) (PreH4 : ((0 : Int) <= rows)) (PreH5 : (rows <= INT_MAX)) (PreH6 : ((0 : Int) <= cols)) (PreH7 : (cols <= INT_MAX)) (PreH8 : ((rows * cols) <= INT_MAX)) (PreH9 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) ,
  TT && emp 
|--
  “ ((0 : Int) < mpz_sizeof) ” &&
  “ ((0 : Int) < (unsigned_last_nbits (((rows * cols) * sizeof(struct "__mpz_struct"))) (32))) ” &&
  “ ((unsigned_last_nbits (((rows * cols) * sizeof(struct "__mpz_struct"))) (32)) <= UINT_MAX) ” &&
  “ ((Z.rem (unsigned_last_nbits (((rows * cols) * sizeof(struct "__mpz_struct"))) (32)) mpz_sizeof) = (0 : Int)) ” &&
  “ ((rows * cols) ≠ (0 : Int)) ” &&
  “ (rows = row_count) ” &&
  “ (cols = column_count) ” &&
  “ ((0 : Int) <= rows) ” &&
  “ (rows <= INT_MAX) ” &&
  “ ((0 : Int) <= cols) ” &&
  “ (cols <= INT_MAX) ” &&
  “ ((rows * cols) <= INT_MAX) ” &&
  “ (((rows * cols) * mpz_sizeof) <= UINT_MAX) ”
  &&  emp

noncomputable def create_matrix_gmp_partial_solve_wit_1 : Prop := create_matrix_gmp_partial_solve_wit_1_pure -> create_matrix_gmp_partial_solve_wit_1_aux

noncomputable def create_matrix_gmp_partial_solve_wit_2 : Prop :=
  forall (row_count : Int) (column_count : Int) (entries : (List Int)) (count : Int) (matrix : Int) (i : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (count = (row_count * column_count))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH6 : (matrix ≠ (0 : Int))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Int) (entries)) = i)) (PreH10 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < i)) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) ,
  (mpz_array matrix i entries)
  ** (mpz_raw_range matrix i count)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < count) ” &&
  “ (i < count) ” &&
  “ (count = (row_count * column_count)) ” &&
  “ ((0 : Int) < count) ” &&
  “ (count <= INT_MAX) ” &&
  “ ((count * mpz_sizeof) <= UINT_MAX) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= count) ” &&
  “ (((@Zlength Int) (entries)) = i) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < i)) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ”
  &&  (mpz_raw_range matrix i count)
  ** (mpz_array matrix i entries)

noncomputable def create_matrix_gmp_partial_solve_wit_3 : Prop :=
  forall (row_count : Int) (column_count : Int) (entries : (List Int)) (count : Int) (matrix : Int) (i : Int) ,
forall (PreH1 : (i < count)) (PreH2 : (count = (row_count * column_count))) (PreH3 : ((0 : Int) < count)) (PreH4 : (count <= INT_MAX)) (PreH5 : ((count * mpz_sizeof) <= UINT_MAX)) (PreH6 : (matrix ≠ (0 : Int))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= count)) (PreH9 : (((@Zlength Int) (entries)) = i)) (PreH10 : forall (index : Int), ((((0 : Int) <= index) ∧ (index < i)) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int)))) ,
  ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |->_)
  ** (mpz_raw_range matrix (i + 1) count)
  ** (mpz_array matrix i entries)
|--
  “ (i < count) ” &&
  “ (count = (row_count * column_count)) ” &&
  “ ((0 : Int) < count) ” &&
  “ (count <= INT_MAX) ” &&
  “ ((count * mpz_sizeof) <= UINT_MAX) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= count) ” &&
  “ (((@Zlength Int) (entries)) = i) ” &&
  “ forall (index : Int), ((((0 : Int) <= index) ∧ (index < i)) -> (((@Znth Int) (index) (entries) ((0 : Int))) = (0 : Int))) ”
  &&  ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |->_)
  ** (mpz_raw_range matrix (i + 1) count)
  ** (mpz_array matrix i entries)

noncomputable def create_matrix_gmp_which_implies_wit_1 : Prop :=
  (
forall (i : Int) (count : Int) (matrix : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < count)) ,
  (mpz_raw_range matrix i count)
|--
  ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |->_)
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_size")) # Int |->_)
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |->_)
  ** (mpz_raw_range matrix (i + 1) count)
) ∨
(
forall (i : Int) (count : Int) (matrix : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < count)) ,
  (mpz_raw_range matrix i count)
|--
  EX x : Int, EX x_2 : Int, EX x_3 : Int,
  ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (x_3))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (x_2))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (x))
  ** (mpz_raw_range matrix (i + 1) count)
)


structure VC_Correct : Type where
  proof_of_create_matrix_gmp_safety_wit_1 : create_matrix_gmp_safety_wit_1
  proof_of_create_matrix_gmp_safety_wit_2 : create_matrix_gmp_safety_wit_2
  proof_of_create_matrix_gmp_safety_wit_3 : create_matrix_gmp_safety_wit_3
  proof_of_create_matrix_gmp_safety_wit_4 : create_matrix_gmp_safety_wit_4
  proof_of_create_matrix_gmp_safety_wit_5 : create_matrix_gmp_safety_wit_5
  proof_of_create_matrix_gmp_safety_wit_6 : create_matrix_gmp_safety_wit_6
  proof_of_create_matrix_gmp_partial_solve_wit_1 : create_matrix_gmp_partial_solve_wit_1
  proof_of_create_matrix_gmp_partial_solve_wit_2 : create_matrix_gmp_partial_solve_wit_2
  proof_of_create_matrix_gmp_partial_solve_wit_3 : create_matrix_gmp_partial_solve_wit_3
  proof_of_create_matrix_gmp_entail_wit_1 : create_matrix_gmp_entail_wit_1
  proof_of_create_matrix_gmp_entail_wit_2 : create_matrix_gmp_entail_wit_2
  proof_of_create_matrix_gmp_return_wit_1 : create_matrix_gmp_return_wit_1
  proof_of_create_matrix_gmp_return_wit_2 : create_matrix_gmp_return_wit_2
  proof_of_create_matrix_gmp_partial_solve_wit_1_pure : create_matrix_gmp_partial_solve_wit_1_pure
  proof_of_create_matrix_gmp_which_implies_wit_1 : create_matrix_gmp_which_implies_wit_1

end SimpleC.EE.test_code_verify.create_matrix_gmp_goal
