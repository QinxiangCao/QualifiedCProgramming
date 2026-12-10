import SimpleC.SL.LeanPrinterPrelude

import SimpleC.EE.test_code_verify.gmp_array_model

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.test_code_verify.free_matrix_gmp_goal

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

noncomputable def free_matrix_gmp_safety_wit_1 : Prop :=
  forall (l : (List Int)) (rows : Int) (cols : Int) (matrix : Int) ,
forall (PreH1 : ((0 : Int) <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : ((0 : Int) <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols) <= INT_MAX)) (PreH6 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH7 : (((rows * cols) > (0 : Int)) -> (matrix ≠ (0 : Int)))) ,
  ((( &( "count" ) )) # Int |->_)
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** (mpz_array matrix (rows * cols) l)
|--
  “ ((rows * cols) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (rows * cols)) ”

noncomputable def free_matrix_gmp_safety_wit_2 : Prop :=
  forall (l : (List Int)) (rows : Int) (cols : Int) (matrix : Int) ,
forall (PreH1 : ((0 : Int) <= rows)) (PreH2 : (rows <= INT_MAX)) (PreH3 : ((0 : Int) <= cols)) (PreH4 : (cols <= INT_MAX)) (PreH5 : ((rows * cols) <= INT_MAX)) (PreH6 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH7 : (((rows * cols) > (0 : Int)) -> (matrix ≠ (0 : Int)))) ,
  ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** (mpz_array matrix (rows * cols) l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def free_matrix_gmp_safety_wit_3 : Prop :=
  forall (l : (List Int)) (rows : Int) (cols : Int) (matrix : Int) ,
forall (PreH1 : ((rows * cols) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((0 : Int) <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols) <= INT_MAX)) (PreH7 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH8 : (((rows * cols) > (0 : Int)) -> (matrix ≠ (0 : Int)))) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "count" ) )) # Int |-> ((rows * cols)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** (mpz_array matrix (rows * cols) l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def free_matrix_gmp_safety_wit_4 : Prop :=
  forall (rows : Int) (cols : Int) (matrix : Int) (w : (List Int)) (count : Int) (i : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (i < count)) (PreH2 : ((0 : Int) < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) ,
  ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (store_array_rec mpz_store matrix (i + 1) count ((@sublist Int) (1) ((count - i)) (w)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** (mpz_raw_range matrix (0 : Int) i)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def free_matrix_gmp_safety_wit_5 : Prop :=
  forall (rows : Int) (cols : Int) (matrix : Int) (w : (List Int)) (count : Int) (i : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (i < count)) (PreH2 : ((0 : Int) < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) ,
  ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "count" ) )) # Int |-> (count))
  ** (store_array_rec mpz_store matrix (i + 1) count ((@sublist Int) (1) ((count - i)) (w)))
  ** ((( &( "rows" ) )) # Int |-> (rows))
  ** ((( &( "cols" ) )) # Int |-> (cols))
  ** (mpz_raw_range matrix (0 : Int) i)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def free_matrix_gmp_entail_wit_1 : Prop :=
  (
forall (l : (List Int)) (rows : Int) (cols : Int) (matrix : Int) ,
forall (PreH1 : ((rows * cols) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((0 : Int) <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols) <= INT_MAX)) (PreH7 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH8 : (((rows * cols) > (0 : Int)) -> (matrix ≠ (0 : Int)))) ,
  (mpz_array matrix (rows * cols) l)
|--
  EX w : (List Int),
  “ ((0 : Int) < (rows * cols)) ” &&
  “ ((rows * cols) <= INT_MAX) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (rows * cols)) ”
  &&  (mpz_raw_range matrix (0 : Int) (0 : Int))
  ** (store_array_rec mpz_store matrix (0 : Int) (rows * cols) w)
) ∨
(
forall (l : (List Int)) (rows : Int) (cols : Int) (matrix : Int) ,
forall (PreH1 : ((rows * cols) ≠ (0 : Int))) (PreH2 : ((0 : Int) <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((0 : Int) <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols) <= INT_MAX)) (PreH7 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH8 : (((rows * cols) > (0 : Int)) -> (matrix ≠ (0 : Int)))) ,
  (mpz_array matrix (rows * cols) l)
|--
  EX w : (List Int),
  “ ((0 : Int) < (rows * cols)) ” &&
  “ ((rows * cols) <= INT_MAX) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (rows * cols)) ”
  &&  (mpz_raw_range matrix (0 : Int) (0 : Int))
  ** (store_array_rec mpz_store matrix (0 : Int) (rows * cols) w)
)

noncomputable def free_matrix_gmp_entail_wit_2 : Prop :=
  (
forall (matrix : Int) (w : (List Int)) (count : Int) (i : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (i < count)) (PreH2 : ((0 : Int) < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) ,
  ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_array_rec mpz_store matrix (i + 1) count ((@sublist Int) (1) ((count - i)) (w)))
  ** (mpz_raw_range matrix (0 : Int) i)
|--
  EX w_2 : (List Int),
  “ ((0 : Int) < count) ” &&
  “ (count <= INT_MAX) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= count) ”
  &&  (mpz_raw_range matrix (0 : Int) (i + 1))
  ** (store_array_rec mpz_store matrix (i + 1) count w_2)
) ∨
(
forall (matrix : Int) (w : (List Int)) (count : Int) (i : Int) (size : Int) (cap : Int) (ptr : Int) ,
forall (PreH1 : (cap <= INT_MAX)) (PreH2 : (size <= INT_MAX)) (PreH3 : (cap >= INT_MIN)) (PreH4 : (size >= INT_MIN)) (PreH5 : (i < count)) (PreH6 : ((0 : Int) < count)) (PreH7 : (count <= INT_MAX)) (PreH8 : (matrix ≠ (0 : Int))) (PreH9 : ((0 : Int) <= i)) (PreH10 : (i <= count)) ,
  ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_size")) # Int |-> (size))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_alloc")) # Int |-> (cap))
  ** ((&(((matrix + (i * sizeof(struct "__mpz_struct"))) # "__mpz_struct")  ->ₛ "_mp_d")) # Ptr |-> (ptr))
  ** (store_array_rec mpz_store matrix (i + 1) count ((@sublist Int) (1) ((count - i)) (w)))
  ** (mpz_raw_range matrix (0 : Int) i)
|--
  EX w_2 : (List Int),
  “ ((0 : Int) < count) ” &&
  “ (count <= INT_MAX) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= count) ”
  &&  (mpz_raw_range matrix (0 : Int) (i + 1))
  ** (store_array_rec mpz_store matrix (i + 1) count w_2)
)

noncomputable def free_matrix_gmp_return_wit_1 : Prop :=
  (
forall (l : (List Int)) (rows : Int) (cols : Int) (matrix : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : ((0 : Int) <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((0 : Int) <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols) <= INT_MAX)) (PreH7 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH8 : (((rows * cols) > (0 : Int)) -> (matrix ≠ (0 : Int)))) ,
  (mpz_array matrix (rows * cols) l)
|--
  TT && emp 
) ∨
(
forall (l : (List Int)) (rows : Int) (cols : Int) (matrix : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : ((0 : Int) <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((0 : Int) <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols) <= INT_MAX)) (PreH7 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH8 : (((rows * cols) > (0 : Int)) -> (matrix ≠ (0 : Int)))) ,
  (mpz_array matrix (rows * cols) l)
|--
  TT && emp 
)

noncomputable def free_matrix_gmp_return_wit_1_split_goal_spatial : Prop :=
  forall (l : (List Int)) (rows : Int) (cols : Int) (matrix : Int) ,
forall (PreH1 : ((rows * cols) = (0 : Int))) (PreH2 : ((0 : Int) <= rows)) (PreH3 : (rows <= INT_MAX)) (PreH4 : ((0 : Int) <= cols)) (PreH5 : (cols <= INT_MAX)) (PreH6 : ((rows * cols) <= INT_MAX)) (PreH7 : (((rows * cols) * mpz_sizeof) <= UINT_MAX)) (PreH8 : (((rows * cols) > (0 : Int)) -> (matrix ≠ (0 : Int)))) ,
  (mpz_array matrix (rows * cols) l)
|--
  TT && emp 

noncomputable def free_matrix_gmp_return_wit_2 : Prop :=
  (
forall (matrix : Int) (w : (List Int)) (count : Int) (i : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : ((0 : Int) < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) ,
  (store_array_rec mpz_store matrix i count w)
|--
  TT && emp 
) ∨
(
forall (matrix : Int) (w : (List Int)) (count : Int) (i : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : ((0 : Int) < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) ,
  (store_array_rec mpz_store matrix i count w)
|--
  TT && emp 
)

noncomputable def free_matrix_gmp_return_wit_2_split_goal_spatial : Prop :=
  forall (matrix : Int) (w : (List Int)) (count : Int) (i : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : ((0 : Int) < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) ,
  (store_array_rec mpz_store matrix i count w)
|--
  TT && emp 

noncomputable def free_matrix_gmp_partial_solve_wit_1 : Prop :=
  forall (matrix : Int) (w : (List Int)) (count : Int) (i : Int) ,
forall (PreH1 : (i < count)) (PreH2 : ((0 : Int) < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) ,
  (mpz_raw_range matrix (0 : Int) i)
  ** (store_array_rec mpz_store matrix i count w)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < count) ” &&
  “ (i < count) ” &&
  “ ((0 : Int) < count) ” &&
  “ (count <= INT_MAX) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= count) ”
  &&  (store_array_rec mpz_store matrix i count w)
  ** (mpz_raw_range matrix (0 : Int) i)

noncomputable def free_matrix_gmp_partial_solve_wit_2 : Prop :=
  forall (matrix : Int) (w : (List Int)) (count : Int) (i : Int) ,
forall (PreH1 : (i < count)) (PreH2 : ((0 : Int) < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) ,
  (store_Z (matrix + (i * sizeof(struct "__mpz_struct"))) ((@Znth Int) ((0 : Int)) (w) ((0 : Int))))
  ** (store_array_rec mpz_store matrix (i + 1) count ((@sublist Int) (1) ((count - i)) (w)))
  ** (mpz_raw_range matrix (0 : Int) i)
|--
  “ (i < count) ” &&
  “ ((0 : Int) < count) ” &&
  “ (count <= INT_MAX) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= count) ”
  &&  (store_Z (matrix + (i * sizeof(struct "__mpz_struct"))) ((@Znth Int) ((0 : Int)) (w) ((0 : Int))))
  ** (store_array_rec mpz_store matrix (i + 1) count ((@sublist Int) (1) ((count - i)) (w)))
  ** (mpz_raw_range matrix (0 : Int) i)

noncomputable def free_matrix_gmp_partial_solve_wit_3 : Prop :=
  forall (matrix : Int) (w : (List Int)) (count : Int) (i : Int) ,
forall (PreH1 : (i >= count)) (PreH2 : ((0 : Int) < count)) (PreH3 : (count <= INT_MAX)) (PreH4 : (matrix ≠ (0 : Int))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= count)) ,
  (mpz_raw_range matrix (0 : Int) i)
  ** (store_array_rec mpz_store matrix i count w)
|--
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) < i) ” &&
  “ (i >= count) ” &&
  “ ((0 : Int) < count) ” &&
  “ (count <= INT_MAX) ” &&
  “ (matrix ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= count) ”
  &&  (mpz_raw_range matrix (0 : Int) i)
  ** (store_array_rec mpz_store matrix i count w)

noncomputable def free_matrix_gmp_which_implies_wit_1 : Prop :=
  (
forall (w : (List Int)) (i : Int) (count : Int) (matrix : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < count)) ,
  (store_array_rec mpz_store matrix i count w)
|--
  (store_Z (matrix + (i * sizeof(struct "__mpz_struct"))) ((@Znth Int) ((0 : Int)) (w) ((0 : Int))))
  ** (store_array_rec mpz_store matrix (i + 1) count ((@sublist Int) (1) ((count - i)) (w)))
) ∨
(
forall (w : (List Int)) (i : Int) (count : Int) (matrix : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < count)) ,
  (store_array_rec mpz_store matrix i count w)
|--
  (store_Z (matrix + (i * sizeof(struct "__mpz_struct"))) ((@Znth Int) ((0 : Int)) (w) ((0 : Int))))
  ** (store_array_rec mpz_store matrix (i + 1) count ((@sublist Int) (1) ((count - i)) (w)))
)

noncomputable def free_matrix_gmp_which_implies_wit_1_split_goal_spatial : Prop :=
  forall (w : (List Int)) (i : Int) (count : Int) (matrix : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < count)) ,
  (store_array_rec mpz_store matrix i count w)
|--
  (store_Z (matrix + (i * sizeof(struct "__mpz_struct"))) ((@Znth Int) ((0 : Int)) (w) ((0 : Int))))
  ** (store_array_rec mpz_store matrix (i + 1) count ((@sublist Int) (1) ((count - i)) (w)))


structure VC_Correct : Type where
  proof_of_free_matrix_gmp_safety_wit_1 : free_matrix_gmp_safety_wit_1
  proof_of_free_matrix_gmp_safety_wit_2 : free_matrix_gmp_safety_wit_2
  proof_of_free_matrix_gmp_safety_wit_3 : free_matrix_gmp_safety_wit_3
  proof_of_free_matrix_gmp_safety_wit_4 : free_matrix_gmp_safety_wit_4
  proof_of_free_matrix_gmp_safety_wit_5 : free_matrix_gmp_safety_wit_5
  proof_of_free_matrix_gmp_partial_solve_wit_1 : free_matrix_gmp_partial_solve_wit_1
  proof_of_free_matrix_gmp_partial_solve_wit_2 : free_matrix_gmp_partial_solve_wit_2
  proof_of_free_matrix_gmp_partial_solve_wit_3 : free_matrix_gmp_partial_solve_wit_3
  proof_of_free_matrix_gmp_entail_wit_1 : free_matrix_gmp_entail_wit_1
  proof_of_free_matrix_gmp_entail_wit_2 : free_matrix_gmp_entail_wit_2
  proof_of_free_matrix_gmp_return_wit_1 : free_matrix_gmp_return_wit_1
  proof_of_free_matrix_gmp_return_wit_2 : free_matrix_gmp_return_wit_2
  proof_of_free_matrix_gmp_which_implies_wit_1 : free_matrix_gmp_which_implies_wit_1

end SimpleC.EE.test_code_verify.free_matrix_gmp_goal
