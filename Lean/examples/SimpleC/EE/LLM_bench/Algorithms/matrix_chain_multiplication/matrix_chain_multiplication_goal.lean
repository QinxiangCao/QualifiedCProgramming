import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program
import SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program
open SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance matrix_chain_multiplication_goalSacContext : SacContext := ⟨naive_C_Rules⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
private abbrev generatedRules : AggregateRules :=
  { toSeparationLogicSig := SacContext.rules,
    Arch := SacContext.arch, Endian := SacContext.endian }

private noncomputable abbrev generatedStoreString := generatedRules.store_string
private noncomputable abbrev generatedStoreStringLit := generatedRules.store_stringLit
private noncomputable abbrev charArray := naive_C_Rules.CharArray
private noncomputable abbrev charArray2 := naive_C_Rules.CharArray2
private noncomputable abbrev charArray3 := naive_C_Rules.CharArray3
private noncomputable abbrev charPtrArray2 := naive_C_Rules.CharPtrArray2
private noncomputable abbrev ucharArray := naive_C_Rules.UCharArray
private noncomputable abbrev ucharArray2 := naive_C_Rules.UCharArray2
private noncomputable abbrev ucharArray3 := naive_C_Rules.UCharArray3
private noncomputable abbrev ucharPtrArray2 := naive_C_Rules.UCharPtrArray2
private noncomputable abbrev shortArray := naive_C_Rules.ShortArray
private noncomputable abbrev shortArray2 := naive_C_Rules.ShortArray2
private noncomputable abbrev shortArray3 := naive_C_Rules.ShortArray3
private noncomputable abbrev shortPtrArray2 := naive_C_Rules.ShortPtrArray2
private noncomputable abbrev ushortArray := naive_C_Rules.UShortArray
private noncomputable abbrev ushortArray2 := naive_C_Rules.UShortArray2
private noncomputable abbrev ushortArray3 := naive_C_Rules.UShortArray3
private noncomputable abbrev ushortPtrArray2 := naive_C_Rules.UShortPtrArray2
private noncomputable abbrev intArray := naive_C_Rules.IntArray
private noncomputable abbrev intArray2 := naive_C_Rules.IntArray2
private noncomputable abbrev intArray3 := naive_C_Rules.IntArray3
private noncomputable abbrev intPtrArray2 := naive_C_Rules.IntPtrArray2
private noncomputable abbrev uintArray := naive_C_Rules.UIntArray
private noncomputable abbrev uintArray2 := naive_C_Rules.UIntArray2
private noncomputable abbrev uintArray3 := naive_C_Rules.UIntArray3
private noncomputable abbrev uintPtrArray2 := naive_C_Rules.UIntPtrArray2
private noncomputable abbrev int64Array := naive_C_Rules.Int64Array
private noncomputable abbrev int64Array2 := naive_C_Rules.Int64Array2
private noncomputable abbrev int64Array3 := naive_C_Rules.Int64Array3
private noncomputable abbrev int64PtrArray2 := naive_C_Rules.Int64PtrArray2
private noncomputable abbrev uint64Array := naive_C_Rules.UInt64Array
private noncomputable abbrev uint64Array2 := naive_C_Rules.UInt64Array2
private noncomputable abbrev uint64Array3 := naive_C_Rules.UInt64Array3
private noncomputable abbrev uint64PtrArray2 := naive_C_Rules.UInt64PtrArray2
private noncomputable abbrev boolArray := naive_C_Rules.BoolArray
private noncomputable abbrev boolArray2 := naive_C_Rules.BoolArray2
private noncomputable abbrev boolArray3 := naive_C_Rules.BoolArray3
private noncomputable abbrev int128Array := naive_C_Rules.Int128Array
private noncomputable abbrev int128Array2 := naive_C_Rules.Int128Array2
private noncomputable abbrev int128Array3 := naive_C_Rules.Int128Array3
private noncomputable abbrev uint128Array := naive_C_Rules.UInt128Array
private noncomputable abbrev uint128Array2 := naive_C_Rules.UInt128Array2
private noncomputable abbrev uint128Array3 := naive_C_Rules.UInt128Array3
private noncomputable abbrev floatArray := naive_C_Rules.FloatArray
private noncomputable abbrev floatArray2 := naive_C_Rules.FloatArray2
private noncomputable abbrev floatArray3 := naive_C_Rules.FloatArray3
private noncomputable abbrev doubleArray := naive_C_Rules.DoubleArray
private noncomputable abbrev doubleArray2 := naive_C_Rules.DoubleArray2
private noncomputable abbrev doubleArray3 := naive_C_Rules.DoubleArray3
private noncomputable abbrev longDoubleArray := naive_C_Rules.LongDoubleArray
private noncomputable abbrev longDoubleArray2 := naive_C_Rules.LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := naive_C_Rules.LongDoubleArray3
private noncomputable abbrev ptrArray := naive_C_Rules.PtrArray
private noncomputable abbrev ptrArray2 := naive_C_Rules.PtrArray2
private noncomputable abbrev ptrArray3 := naive_C_Rules.PtrArray3
private noncomputable abbrev ptrPtrArray2 := naive_C_Rules.PtrPtrArray2
private noncomputable abbrev store_string := naive_C_Rules.store_string

private noncomputable abbrev store_stringLit := naive_C_Rules.store_stringLit

noncomputable def matrixChainMinCost_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** (intArray.undef_full ( &( "cost" ) ) 64)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def matrixChainMinCost_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= (matrix_count * matrix_count))) (PreH6 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH9 : (((@Zlength Int) (cost_l)) = i)) (PreH10 : ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l)) ,
  ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.seg ( &( "cost" ) ) (0 : Int) i cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) i (matrix_count * matrix_count))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((matrix_count * matrix_count) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (matrix_count * matrix_count)) ”

noncomputable def matrixChainMinCost_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < (matrix_count * matrix_count))) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (matrix_count * matrix_count))) (PreH7 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH10 : (((@Zlength Int) (cost_l)) = i)) (PreH11 : ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l)) ,
  ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.seg ( &( "cost" ) ) (0 : Int) i cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) i (matrix_count * matrix_count))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def matrixChainMinCost_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < (matrix_count * matrix_count))) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (matrix_count * matrix_count))) (PreH7 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH10 : (((@Zlength Int) (cost_l)) = i)) (PreH11 : ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l)) ,
  (intArray.seg ( &( "cost" ) ) (0 : Int) (i + 1) (cost_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "cost" ) ) (i + 1) (matrix_count * matrix_count))
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def matrixChainMinCost_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < (matrix_count * matrix_count))) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (matrix_count * matrix_count))) (PreH7 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH10 : (((@Zlength Int) (cost_l)) = i)) (PreH11 : ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l)) ,
  (intArray.seg ( &( "cost" ) ) (0 : Int) (i + 1) (cost_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "cost" ) ) (i + 1) (matrix_count * matrix_count))
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrixChainMinCost_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (matrix_count * matrix_count))) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (matrix_count * matrix_count))) (PreH7 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH10 : (((@Zlength Int) (cost_l)) = i)) (PreH11 : ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l)) ,
  ((( &( "chain_length" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.seg ( &( "cost" ) ) (0 : Int) i cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) i (matrix_count * matrix_count))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def matrixChainMinCost_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) ,
forall (PreH1 : (chain_length <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= (matrix_count + 1))) (PreH8 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH13 : (1 <= chain_length)) (PreH14 : (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def matrixChainMinCost_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH4 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH5 : (2 <= chain_length)) (PreH6 : (chain_length <= matrix_count)) (PreH7 : ((0 : Int) <= left)) (PreH8 : (left <= ((matrix_count - chain_length) + 1))) (PreH9 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH14 : (1 <= chain_length)) (PreH15 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((left + chain_length) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + chain_length)) ”

noncomputable def matrixChainMinCost_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (((left + chain_length) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left + chain_length) - 1)) ”

noncomputable def matrixChainMinCost_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((left + chain_length) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + chain_length)) ”

noncomputable def matrixChainMinCost_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrixChainMinCost_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((((Znth ((left * matrix_count) + left) cost_l (0 : Int)) + (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (left + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth ((left * matrix_count) + left) cost_l (0 : Int)) + (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (left + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int))))) ”

noncomputable def matrixChainMinCost_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((((Znth left dimensions_l (0 : Int)) * (Znth (left + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth left dimensions_l (0 : Int)) * (Znth (left + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int)))) ”

noncomputable def matrixChainMinCost_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((right + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right + 1)) ”

noncomputable def matrixChainMinCost_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (((Znth left dimensions_l (0 : Int)) * (Znth (left + 1) dimensions_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth left dimensions_l (0 : Int)) * (Znth (left + 1) dimensions_l (0 : Int)))) ”

noncomputable def matrixChainMinCost_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((left + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + 1)) ”

noncomputable def matrixChainMinCost_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (((Znth ((left * matrix_count) + left) cost_l (0 : Int)) + (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) + (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) ”

noncomputable def matrixChainMinCost_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((((left + 1) * matrix_count) + right) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((left + 1) * matrix_count) + right)) ”

noncomputable def matrixChainMinCost_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (((left + 1) * matrix_count) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left + 1) * matrix_count)) ”

noncomputable def matrixChainMinCost_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((left + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + 1)) ”

noncomputable def matrixChainMinCost_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((( &( "best" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (((left * matrix_count) + left) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left * matrix_count) + left)) ”

noncomputable def matrixChainMinCost_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((( &( "best" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((left * matrix_count) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left * matrix_count)) ”

noncomputable def matrixChainMinCost_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrixChainMinCost_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrixChainMinCost_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "best" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrixChainMinCost_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((( &( "split" ) )) # Int |->_)
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "best" ) )) # Int |-> ((((Znth ((left * matrix_count) + left) cost_l (0 : Int)) + (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (left + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int))))))
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((left + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + 1)) ”

noncomputable def matrixChainMinCost_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((( &( "split" ) )) # Int |->_)
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "best" ) )) # Int |-> ((((Znth ((left * matrix_count) + left) cost_l (0 : Int)) + (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (left + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int))))))
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrixChainMinCost_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((((Znth ((left * matrix_count) + split) cost_l (0 : Int)) + (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (split + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int)))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth ((left * matrix_count) + split) cost_l (0 : Int)) + (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (split + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int))))) ”

noncomputable def matrixChainMinCost_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((((Znth left dimensions_l (0 : Int)) * (Znth (split + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth left dimensions_l (0 : Int)) * (Znth (split + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int)))) ”

noncomputable def matrixChainMinCost_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((right + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right + 1)) ”

noncomputable def matrixChainMinCost_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (((Znth left dimensions_l (0 : Int)) * (Znth (split + 1) dimensions_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth left dimensions_l (0 : Int)) * (Znth (split + 1) dimensions_l (0 : Int)))) ”

noncomputable def matrixChainMinCost_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((split + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (split + 1)) ”

noncomputable def matrixChainMinCost_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (((Znth ((left * matrix_count) + split) cost_l (0 : Int)) + (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) + (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) ”

noncomputable def matrixChainMinCost_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((((split + 1) * matrix_count) + right) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((split + 1) * matrix_count) + right)) ”

noncomputable def matrixChainMinCost_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (((split + 1) * matrix_count) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((split + 1) * matrix_count)) ”

noncomputable def matrixChainMinCost_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((split + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (split + 1)) ”

noncomputable def matrixChainMinCost_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (((left * matrix_count) + split) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left * matrix_count) + split)) ”

noncomputable def matrixChainMinCost_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((left * matrix_count) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left * matrix_count)) ”

noncomputable def matrixChainMinCost_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrixChainMinCost_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrixChainMinCost_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrixChainMinCost_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) (candidate : Int) ,
forall (PreH1 : (candidate < best)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split < right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : ((0 : Int) <= candidate)) (PreH16 : (candidate <= 7000000)) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH19 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH24 : (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate)) (PreH25 : (1 <= chain_length)) (PreH26 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (candidate))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((split + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (split + 1)) ”

noncomputable def matrixChainMinCost_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) (candidate : Int) ,
forall (PreH1 : (candidate < best)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split < right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : ((0 : Int) <= candidate)) (PreH16 : (candidate <= 7000000)) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH19 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH24 : (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate)) (PreH25 : (1 <= chain_length)) (PreH26 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (candidate))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrixChainMinCost_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) (candidate : Int) ,
forall (PreH1 : (candidate >= best)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split < right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : ((0 : Int) <= candidate)) (PreH16 : (candidate <= 7000000)) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH19 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH24 : (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate)) (PreH25 : (1 <= chain_length)) (PreH26 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((split + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (split + 1)) ”

noncomputable def matrixChainMinCost_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) (candidate : Int) ,
forall (PreH1 : (candidate >= best)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split < right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : ((0 : Int) <= candidate)) (PreH16 : (candidate <= 7000000)) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH19 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH24 : (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate)) (PreH25 : (1 <= chain_length)) (PreH26 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "split" ) )) # Int |-> (split))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrixChainMinCost_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7000000)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + right))) (PreH13 : (((left * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH15 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH16 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH21 : (1 <= chain_length)) (PreH22 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best)) (PreH23 : (MatrixChainIntervalMinimum dimensions_l left right best)) ,
  ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (((left * matrix_count) + right) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left * matrix_count) + right)) ”

noncomputable def matrixChainMinCost_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7000000)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + right))) (PreH13 : (((left * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH15 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH16 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH21 : (1 <= chain_length)) (PreH22 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best)) (PreH23 : (MatrixChainIntervalMinimum dimensions_l left right best)) ,
  ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "best" ) )) # Int |-> (best))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((left * matrix_count) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left * matrix_count)) ”

noncomputable def matrixChainMinCost_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7000000)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + right))) (PreH13 : (((left * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH15 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH16 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH21 : (1 <= chain_length)) (PreH22 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best)) (PreH23 : (MatrixChainIntervalMinimum dimensions_l left right best)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) ((@replace_Znth Int) (((left * matrix_count) + right)) (best) (cost_l)))
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((left + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + 1)) ”

noncomputable def matrixChainMinCost_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7000000)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + right))) (PreH13 : (((left * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH15 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH16 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH21 : (1 <= chain_length)) (PreH22 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best)) (PreH23 : (MatrixChainIntervalMinimum dimensions_l left right best)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) ((@replace_Znth Int) (((left * matrix_count) + right)) (best) (cost_l)))
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrixChainMinCost_safety_wit_50 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) > matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((chain_length + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (chain_length + 1)) ”

noncomputable def matrixChainMinCost_safety_wit_51 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) > matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** ((( &( "chain_length" ) )) # Int |-> (chain_length))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrixChainMinCost_safety_wit_52 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) ,
forall (PreH1 : (chain_length > matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= (matrix_count + 1))) (PreH8 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH13 : (1 <= chain_length)) (PreH14 : (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length)) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ ((matrix_count - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (matrix_count - 1)) ”

noncomputable def matrixChainMinCost_safety_wit_53 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) ,
forall (PreH1 : (chain_length > matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= (matrix_count + 1))) (PreH8 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH13 : (1 <= chain_length)) (PreH14 : (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length)) ,
  ((( &( "result" ) )) # Int |->_)
  ** ((( &( "dimensions" ) )) # Ptr |-> (dimensions))
  ** ((( &( "matrix_count" ) )) # Int |-> (matrix_count))
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def matrixChainMinCost_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) ,
  (intArray.undef_full ( &( "cost" ) ) 64)
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
|--
  EX cost_l : (List Int),
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (matrix_count * matrix_count)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ (((@Zlength Int) (cost_l)) = (0 : Int)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l) ”
  &&  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.seg ( &( "cost" ) ) (0 : Int) (0 : Int) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (0 : Int) (matrix_count * matrix_count))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
) ∨
(
forall (dimensions_l : (List Int)) (matrix_count : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) ,
  (intArray.undef_full ( &( "cost" ) ) 64)
|--
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  (intArray.undef_seg ( &( "cost" ) ) (0 : Int) (matrix_count * matrix_count))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
)

noncomputable def matrixChainMinCost_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) ,
  (intArray.undef_full ( &( "cost" ) ) 64)
|--
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) (@List.nil Int)) ”

noncomputable def matrixChainMinCost_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) ,
  (intArray.undef_full ( &( "cost" ) ) 64)
|--
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”

noncomputable def matrixChainMinCost_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) ,
  (intArray.undef_full ( &( "cost" ) ) 64)
|--
  (intArray.undef_seg ( &( "cost" ) ) (0 : Int) (matrix_count * matrix_count))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)

noncomputable def matrixChainMinCost_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < (matrix_count * matrix_count))) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (matrix_count * matrix_count))) (PreH7 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH10 : (((@Zlength Int) (cost_l)) = i)) (PreH11 : ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l)) ,
  (intArray.seg ( &( "cost" ) ) (0 : Int) (i + 1) (cost_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "cost" ) ) (i + 1) (matrix_count * matrix_count))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  EX cost_l_2 : (List Int),
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= (matrix_count * matrix_count)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ (((@Zlength Int) (cost_l_2)) = (i + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l_2) ”
  &&  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.seg ( &( "cost" ) ) (0 : Int) (i + 1) cost_l_2)
  ** (intArray.undef_seg ( &( "cost" ) ) (i + 1) (matrix_count * matrix_count))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
) ∨
(
forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < (matrix_count * matrix_count))) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (matrix_count * matrix_count))) (PreH7 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH10 : (((@Zlength Int) (cost_l)) = i)) (PreH11 : ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) (cost_l ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((cost_l ++ ((0 : Int) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def matrixChainMinCost_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < (matrix_count * matrix_count))) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (matrix_count * matrix_count))) (PreH7 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH10 : (((@Zlength Int) (cost_l)) = i)) (PreH11 : ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l)) ,
  ((@Forall Int) ((@Eq Int) ((0 : Int))) (cost_l ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def matrixChainMinCost_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < (matrix_count * matrix_count))) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (matrix_count * matrix_count))) (PreH7 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH10 : (((@Zlength Int) (cost_l)) = i)) (PreH11 : ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l)) ,
  (((@Zlength Int) ((cost_l ++ ((0 : Int) :: (@List.nil Int))))) = (i + 1))

noncomputable def matrixChainMinCost_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (matrix_count * matrix_count))) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (matrix_count * matrix_count))) (PreH7 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH10 : (((@Zlength Int) (cost_l)) = i)) (PreH11 : ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.seg ( &( "cost" ) ) (0 : Int) i cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) i (matrix_count * matrix_count))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  EX cost_l_2 : (List Int),
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l_2)) = (matrix_count * matrix_count)) ” &&
  “ (2 <= 2) ” &&
  “ (2 <= (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l_2) ” &&
  “ (1 <= 2) ” &&
  “ (MatrixChainLengthsComplete dimensions_l cost_l_2 matrix_count 2) ”
  &&  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l_2)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
) ∨
(
forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (matrix_count * matrix_count))) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (matrix_count * matrix_count))) (PreH7 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH10 : (((@Zlength Int) (cost_l)) = i)) (PreH11 : ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l)) ,
  TT && emp 
|--
  “ (MatrixChainLengthsComplete dimensions_l cost_l matrix_count 2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l) ”
  &&  emp
)

noncomputable def matrixChainMinCost_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (matrix_count * matrix_count))) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (matrix_count * matrix_count))) (PreH7 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH10 : (((@Zlength Int) (cost_l)) = i)) (PreH11 : ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l)) ,
  (MatrixChainLengthsComplete dimensions_l cost_l matrix_count 2)

noncomputable def matrixChainMinCost_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (matrix_count * matrix_count))) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (matrix_count * matrix_count))) (PreH7 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH10 : (((@Zlength Int) (cost_l)) = i)) (PreH11 : ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)

noncomputable def matrixChainMinCost_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (matrix_count * matrix_count))) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (matrix_count * matrix_count))) (PreH7 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH10 : (((@Zlength Int) (cost_l)) = i)) (PreH11 : ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)

noncomputable def matrixChainMinCost_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) ,
forall (PreH1 : (chain_length <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= (matrix_count + 1))) (PreH8 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH13 : (1 <= chain_length)) (PreH14 : (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  EX cost_l_2 : (List Int),
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l_2)) = (matrix_count * matrix_count)) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((matrix_count - chain_length) + 1)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l_2) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainLeftComplete dimensions_l cost_l_2 matrix_count chain_length (0 : Int)) ”
  &&  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l_2)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
) ∨
(
forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) ,
forall (PreH1 : (chain_length <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= (matrix_count + 1))) (PreH8 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH13 : (1 <= chain_length)) (PreH14 : (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length)) ,
  TT && emp 
|--
  “ (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length (0 : Int)) ”
  &&  emp
)

noncomputable def matrixChainMinCost_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) ,
forall (PreH1 : (chain_length <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= (matrix_count + 1))) (PreH8 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH13 : (1 <= chain_length)) (PreH14 : (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length)) ,
  (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length (0 : Int))

noncomputable def matrixChainMinCost_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  EX cost_l_2 : (List Int),
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (((left + chain_length) - 1) = ((left + chain_length) - 1)) ” &&
  “ (left < ((left + chain_length) - 1)) ” &&
  “ (((left + chain_length) - 1) < matrix_count) ” &&
  “ ((0 : Int) <= ((left * matrix_count) + left)) ” &&
  “ (((left * matrix_count) + left) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (((left + 1) * matrix_count) + ((left + chain_length) - 1))) ” &&
  “ ((((left + 1) * matrix_count) + ((left + chain_length) - 1)) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (left + 1)) ” &&
  “ ((left + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (((left + chain_length) - 1) + 1)) ” &&
  “ ((((left + chain_length) - 1) + 1) < (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l_2)) = (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l_2 (0 : Int))) ” &&
  “ ((Znth ((left * matrix_count) + left) cost_l_2 (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l_2 (0 : Int))) ” &&
  “ ((Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l_2 (0 : Int)) <= 7000000) ” &&
  “ (1 <= (Znth left dimensions_l (0 : Int))) ” &&
  “ ((Znth left dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (left + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (left + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l_2) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainLeftComplete dimensions_l cost_l_2 matrix_count chain_length left) ”
  &&  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l_2)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
) ∨
(
forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  TT && emp 
|--
  “ ((Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (left + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (left + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth left dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth left dimensions_l (0 : Int))) ” &&
  “ ((Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int))) ” &&
  “ ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int))) ” &&
  “ ((((left + 1) * matrix_count) + ((left + chain_length) - 1)) < (matrix_count * matrix_count)) ” &&
  “ (((left * matrix_count) + left) < (matrix_count * matrix_count)) ”
  &&  emp
)

noncomputable def matrixChainMinCost_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int)) <= 100)

noncomputable def matrixChainMinCost_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (1 <= (Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int)))

noncomputable def matrixChainMinCost_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)

noncomputable def matrixChainMinCost_entail_wit_5_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (1 <= (Znth (left + 1) dimensions_l (0 : Int)))

noncomputable def matrixChainMinCost_entail_wit_5_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((Znth left dimensions_l (0 : Int)) <= 100)

noncomputable def matrixChainMinCost_entail_wit_5_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (1 <= (Znth left dimensions_l (0 : Int)))

noncomputable def matrixChainMinCost_entail_wit_5_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int)) <= 7000000)

noncomputable def matrixChainMinCost_entail_wit_5_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((0 : Int) <= (Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int)))

noncomputable def matrixChainMinCost_entail_wit_5_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)

noncomputable def matrixChainMinCost_entail_wit_5_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))

noncomputable def matrixChainMinCost_entail_wit_5_split_goal_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((((left + 1) * matrix_count) + ((left + chain_length) - 1)) < (matrix_count * matrix_count))

noncomputable def matrixChainMinCost_entail_wit_5_split_goal_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) <= matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (((left * matrix_count) + left) < (matrix_count * matrix_count))

noncomputable def matrixChainMinCost_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  EX cost_l_2 : (List Int),
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((left + 1) <= (left + 1)) ” &&
  “ ((left + 1) <= right) ” &&
  “ ((0 : Int) <= (((Znth ((left * matrix_count) + left) cost_l (0 : Int)) + (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (left + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int))))) ” &&
  “ ((((Znth ((left * matrix_count) + left) cost_l (0 : Int)) + (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (left + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int)))) <= 7000000) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l_2)) = (matrix_count * matrix_count)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l_2) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainSplitMinimum dimensions_l cost_l_2 matrix_count matrix_count chain_length left (left + 1) (((Znth ((left * matrix_count) + left) cost_l (0 : Int)) + (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (left + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int))))) ”
  &&  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l_2)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
) ∨
(
forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  TT && emp 
|--
  “ (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left (left + 1) (((Znth ((left * matrix_count) + left) cost_l (0 : Int)) + (Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (left + 1) dimensions_l (0 : Int))) * (Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int))))) ” &&
  “ ((((Znth ((left * matrix_count) + left) cost_l (0 : Int)) + (Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (left + 1) dimensions_l (0 : Int))) * (Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int)))) <= 7000000) ”
  &&  emp
)

noncomputable def matrixChainMinCost_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left (left + 1) (((Znth ((left * matrix_count) + left) cost_l (0 : Int)) + (Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (left + 1) dimensions_l (0 : Int))) * (Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int)))))

noncomputable def matrixChainMinCost_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  ((((Znth ((left * matrix_count) + left) cost_l (0 : Int)) + (Znth (((left + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (left + 1) dimensions_l (0 : Int))) * (Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int)))) <= 7000000)

noncomputable def matrixChainMinCost_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  EX cost_l_2 : (List Int),
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((left + 1) <= split) ” &&
  “ (split < right) ” &&
  “ ((0 : Int) <= ((left * matrix_count) + split)) ” &&
  “ (((left * matrix_count) + split) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (((split + 1) * matrix_count) + right)) ” &&
  “ ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (split + 1)) ” &&
  “ ((split + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7000000) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l_2)) = (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l_2 (0 : Int))) ” &&
  “ ((Znth ((left * matrix_count) + split) cost_l_2 (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l_2 (0 : Int))) ” &&
  “ ((Znth (((split + 1) * matrix_count) + right) cost_l_2 (0 : Int)) <= 7000000) ” &&
  “ (1 <= (Znth left dimensions_l (0 : Int))) ” &&
  “ ((Znth left dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (split + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (split + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (right + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (right + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l_2) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainSplitMinimum dimensions_l cost_l_2 matrix_count matrix_count chain_length left split best) ”
  &&  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l_2)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
) ∨
(
forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  TT && emp 
|--
  “ ((Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (split + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (split + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth left dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth left dimensions_l (0 : Int))) ” &&
  “ ((Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int))) ” &&
  “ ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int))) ” &&
  “ ((((split + 1) * matrix_count) + ((left + chain_length) - 1)) < (matrix_count * matrix_count)) ” &&
  “ (((left * matrix_count) + split) < (matrix_count * matrix_count)) ”
  &&  emp
)

noncomputable def matrixChainMinCost_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  ((Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int)) <= 100)

noncomputable def matrixChainMinCost_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (1 <= (Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int)))

noncomputable def matrixChainMinCost_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)

noncomputable def matrixChainMinCost_entail_wit_7_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (1 <= (Znth (split + 1) dimensions_l (0 : Int)))

noncomputable def matrixChainMinCost_entail_wit_7_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  ((Znth left dimensions_l (0 : Int)) <= 100)

noncomputable def matrixChainMinCost_entail_wit_7_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (1 <= (Znth left dimensions_l (0 : Int)))

noncomputable def matrixChainMinCost_entail_wit_7_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  ((Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int)) <= 7000000)

noncomputable def matrixChainMinCost_entail_wit_7_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  ((0 : Int) <= (Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int)))

noncomputable def matrixChainMinCost_entail_wit_7_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)

noncomputable def matrixChainMinCost_entail_wit_7_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))

noncomputable def matrixChainMinCost_entail_wit_7_split_goal_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  ((((split + 1) * matrix_count) + ((left + chain_length) - 1)) < (matrix_count * matrix_count))

noncomputable def matrixChainMinCost_entail_wit_7_split_goal_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split < right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (((left * matrix_count) + split) < (matrix_count * matrix_count))

noncomputable def matrixChainMinCost_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  EX cost_l_2 : (List Int),
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((left + 1) <= split) ” &&
  “ (split < right) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7000000) ” &&
  “ ((0 : Int) <= (((Znth ((left * matrix_count) + split) cost_l (0 : Int)) + (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (split + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int))))) ” &&
  “ ((((Znth ((left * matrix_count) + split) cost_l (0 : Int)) + (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (split + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int)))) <= 7000000) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l_2)) = (matrix_count * matrix_count)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l_2) ” &&
  “ (MatrixChainSplitCandidate dimensions_l cost_l_2 matrix_count left right split (((Znth ((left * matrix_count) + split) cost_l (0 : Int)) + (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (split + 1) dimensions_l (0 : Int))) * (Znth (right + 1) dimensions_l (0 : Int))))) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainSplitMinimum dimensions_l cost_l_2 matrix_count matrix_count chain_length left split best) ”
  &&  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l_2)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
) ∨
(
forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  TT && emp 
|--
  “ (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left ((left + chain_length) - 1) split (((Znth ((left * matrix_count) + split) cost_l (0 : Int)) + (Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (split + 1) dimensions_l (0 : Int))) * (Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int))))) ” &&
  “ ((((Znth ((left * matrix_count) + split) cost_l (0 : Int)) + (Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (split + 1) dimensions_l (0 : Int))) * (Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int)))) <= 7000000) ”
  &&  emp
)

noncomputable def matrixChainMinCost_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left ((left + chain_length) - 1) split (((Znth ((left * matrix_count) + split) cost_l (0 : Int)) + (Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (split + 1) dimensions_l (0 : Int))) * (Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int)))))

noncomputable def matrixChainMinCost_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  ((((Znth ((left * matrix_count) + split) cost_l (0 : Int)) + (Znth (((split + 1) * matrix_count) + ((left + chain_length) - 1)) cost_l (0 : Int))) + (((Znth left dimensions_l (0 : Int)) * (Znth (split + 1) dimensions_l (0 : Int))) * (Znth (((left + chain_length) - 1) + 1) dimensions_l (0 : Int)))) <= 7000000)

noncomputable def matrixChainMinCost_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) (candidate : Int) ,
forall (PreH1 : (candidate < best)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split < right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : ((0 : Int) <= candidate)) (PreH16 : (candidate <= 7000000)) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH19 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH24 : (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate)) (PreH25 : (1 <= chain_length)) (PreH26 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  EX cost_l_2 : (List Int),
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((left + 1) <= (split + 1)) ” &&
  “ ((split + 1) <= right) ” &&
  “ ((0 : Int) <= candidate) ” &&
  “ (candidate <= 7000000) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l_2)) = (matrix_count * matrix_count)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l_2) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainSplitMinimum dimensions_l cost_l_2 matrix_count matrix_count chain_length left (split + 1) candidate) ”
  &&  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l_2)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
) ∨
(
forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) (candidate : Int) ,
forall (PreH1 : (candidate < best)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split < right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : ((0 : Int) <= candidate)) (PreH16 : (candidate <= 7000000)) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH19 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH24 : (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate)) (PreH25 : (1 <= chain_length)) (PreH26 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  TT && emp 
|--
  “ (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left (split + 1) candidate) ”
  &&  emp
)

noncomputable def matrixChainMinCost_entail_wit_9_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) (candidate : Int) ,
forall (PreH1 : (candidate < best)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split < right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : ((0 : Int) <= candidate)) (PreH16 : (candidate <= 7000000)) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH19 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH24 : (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate)) (PreH25 : (1 <= chain_length)) (PreH26 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left (split + 1) candidate)

noncomputable def matrixChainMinCost_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) (candidate : Int) ,
forall (PreH1 : (candidate >= best)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split < right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : ((0 : Int) <= candidate)) (PreH16 : (candidate <= 7000000)) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH19 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH24 : (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate)) (PreH25 : (1 <= chain_length)) (PreH26 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  EX cost_l_2 : (List Int),
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((left + 1) <= (split + 1)) ” &&
  “ ((split + 1) <= right) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7000000) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l_2)) = (matrix_count * matrix_count)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l_2) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainSplitMinimum dimensions_l cost_l_2 matrix_count matrix_count chain_length left (split + 1) best) ”
  &&  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l_2)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
) ∨
(
forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) (candidate : Int) ,
forall (PreH1 : (candidate >= best)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split < right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : ((0 : Int) <= candidate)) (PreH16 : (candidate <= 7000000)) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH19 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH24 : (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate)) (PreH25 : (1 <= chain_length)) (PreH26 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  TT && emp 
|--
  “ (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left (split + 1) best) ”
  &&  emp
)

noncomputable def matrixChainMinCost_entail_wit_9_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) (candidate : Int) ,
forall (PreH1 : (candidate >= best)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split < right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : ((0 : Int) <= candidate)) (PreH16 : (candidate <= 7000000)) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH19 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH24 : (MatrixChainSplitCandidate dimensions_l cost_l matrix_count left right split candidate)) (PreH25 : (1 <= chain_length)) (PreH26 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left (split + 1) best)

noncomputable def matrixChainMinCost_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split >= right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  EX cost_l_2 : (List Int),
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7000000) ” &&
  “ ((0 : Int) <= ((left * matrix_count) + right)) ” &&
  “ (((left * matrix_count) + right) < (matrix_count * matrix_count)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l_2)) = (matrix_count * matrix_count)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l_2) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainSplitMinimum dimensions_l cost_l_2 matrix_count matrix_count chain_length left right best) ” &&
  “ (MatrixChainIntervalMinimum dimensions_l left right best) ”
  &&  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l_2)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
) ∨
(
forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split >= right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  TT && emp 
|--
  “ (MatrixChainIntervalMinimum dimensions_l left ((left + chain_length) - 1) best) ” &&
  “ (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left ((left + chain_length) - 1) best) ” &&
  “ (((left * matrix_count) + ((left + chain_length) - 1)) < (matrix_count * matrix_count)) ”
  &&  emp
)

noncomputable def matrixChainMinCost_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split >= right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (MatrixChainIntervalMinimum dimensions_l left ((left + chain_length) - 1) best)

noncomputable def matrixChainMinCost_entail_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split >= right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left ((left + chain_length) - 1) best)

noncomputable def matrixChainMinCost_entail_wit_10_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (split >= right)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (2 <= chain_length)) (PreH5 : (chain_length <= matrix_count)) (PreH6 : ((0 : Int) <= left)) (PreH7 : ((left + chain_length) <= matrix_count)) (PreH8 : (right = ((left + chain_length) - 1))) (PreH9 : (left < right)) (PreH10 : (right < matrix_count)) (PreH11 : ((left + 1) <= split)) (PreH12 : (split <= right)) (PreH13 : ((0 : Int) <= best)) (PreH14 : (best <= 7000000)) (PreH15 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH16 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH17 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH22 : (1 <= chain_length)) (PreH23 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (((left * matrix_count) + ((left + chain_length) - 1)) < (matrix_count * matrix_count))

noncomputable def matrixChainMinCost_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7000000)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + right))) (PreH13 : (((left * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH15 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH16 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH21 : (1 <= chain_length)) (PreH22 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best)) (PreH23 : (MatrixChainIntervalMinimum dimensions_l left right best)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) ((@replace_Znth Int) (((left * matrix_count) + right)) (best) (cost_l)))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  EX cost_l_2 : (List Int),
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l_2)) = (matrix_count * matrix_count)) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= (left + 1)) ” &&
  “ ((left + 1) <= ((matrix_count - chain_length) + 1)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l_2) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainLeftComplete dimensions_l cost_l_2 matrix_count chain_length (left + 1)) ”
  &&  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l_2)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
) ∨
(
forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7000000)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + right))) (PreH13 : (((left * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH15 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH16 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH21 : (1 <= chain_length)) (PreH22 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best)) (PreH23 : (MatrixChainIntervalMinimum dimensions_l left right best)) ,
  TT && emp 
|--
  “ (MatrixChainLeftComplete dimensions_l ((@replace_Znth Int) (((left * matrix_count) + ((left + chain_length) - 1))) (best) (cost_l)) matrix_count chain_length (left + 1)) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) ((@replace_Znth Int) (((left * matrix_count) + ((left + chain_length) - 1))) (best) (cost_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (((left * matrix_count) + ((left + chain_length) - 1))) (best) (cost_l))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (((left * matrix_count) + ((left + chain_length) - 1))) (best) (cost_l)))) = (matrix_count * matrix_count)) ”
  &&  emp
)

noncomputable def matrixChainMinCost_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7000000)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + right))) (PreH13 : (((left * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH15 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH16 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH21 : (1 <= chain_length)) (PreH22 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best)) (PreH23 : (MatrixChainIntervalMinimum dimensions_l left right best)) ,
  (MatrixChainLeftComplete dimensions_l ((@replace_Znth Int) (((left * matrix_count) + ((left + chain_length) - 1))) (best) (cost_l)) matrix_count chain_length (left + 1))

noncomputable def matrixChainMinCost_entail_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7000000)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + right))) (PreH13 : (((left * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH15 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH16 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH21 : (1 <= chain_length)) (PreH22 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best)) (PreH23 : (MatrixChainIntervalMinimum dimensions_l left right best)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (7000000)) ((@replace_Znth Int) (((left * matrix_count) + ((left + chain_length) - 1))) (best) (cost_l)))

noncomputable def matrixChainMinCost_entail_wit_11_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7000000)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + right))) (PreH13 : (((left * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH15 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH16 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH21 : (1 <= chain_length)) (PreH22 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best)) (PreH23 : (MatrixChainIntervalMinimum dimensions_l left right best)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (((left * matrix_count) + ((left + chain_length) - 1))) (best) (cost_l)))

noncomputable def matrixChainMinCost_entail_wit_11_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7000000)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + right))) (PreH13 : (((left * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH15 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH16 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH21 : (1 <= chain_length)) (PreH22 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best)) (PreH23 : (MatrixChainIntervalMinimum dimensions_l left right best)) ,
  (((@Zlength Int) (((@replace_Znth Int) (((left * matrix_count) + ((left + chain_length) - 1))) (best) (cost_l)))) = (matrix_count * matrix_count))

noncomputable def matrixChainMinCost_entail_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) > matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  EX cost_l_2 : (List Int),
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l_2)) = (matrix_count * matrix_count)) ” &&
  “ (2 <= (chain_length + 1)) ” &&
  “ ((chain_length + 1) <= (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l_2) ” &&
  “ (1 <= (chain_length + 1)) ” &&
  “ (MatrixChainLengthsComplete dimensions_l cost_l_2 matrix_count (chain_length + 1)) ”
  &&  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l_2)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
) ∨
(
forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) > matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  TT && emp 
|--
  “ (MatrixChainLengthsComplete dimensions_l cost_l matrix_count (chain_length + 1)) ”
  &&  emp
)

noncomputable def matrixChainMinCost_entail_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) ,
forall (PreH1 : ((left + chain_length) > matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= matrix_count)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= ((matrix_count - chain_length) + 1))) (PreH10 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH15 : (1 <= chain_length)) (PreH16 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (MatrixChainLengthsComplete dimensions_l cost_l matrix_count (chain_length + 1))

noncomputable def matrixChainMinCost_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) ,
forall (PreH1 : (chain_length > matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= (matrix_count + 1))) (PreH8 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH13 : (1 <= chain_length)) (PreH14 : (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** ((( &( "width" ) )) # Int |-> (matrix_count))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (MatrixChainOptimalCost dimensions_l matrix_count (Znth (matrix_count - 1) cost_l (0 : Int))) ”
  &&  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_full ( &( "cost" ) ) 64)
  ** ((( &( "width" ) )) # Int |->_)
) ∨
(
forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) ,
forall (PreH1 : (chain_length > matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= (matrix_count + 1))) (PreH8 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH13 : (1 <= chain_length)) (PreH14 : (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (MatrixChainOptimalCost dimensions_l matrix_count (Znth (matrix_count - 1) cost_l (0 : Int))) ”
  &&  (intArray.undef_full ( &( "cost" ) ) 64)
)

noncomputable def matrixChainMinCost_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) ,
forall (PreH1 : (chain_length > matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= (matrix_count + 1))) (PreH8 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH13 : (1 <= chain_length)) (PreH14 : (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (MatrixChainOptimalCost dimensions_l matrix_count (Znth (matrix_count - 1) cost_l (0 : Int))) ”

noncomputable def matrixChainMinCost_entail_wit_13_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) ,
forall (PreH1 : (chain_length > matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= (matrix_count + 1))) (PreH8 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH13 : (1 <= chain_length)) (PreH14 : (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  (intArray.undef_full ( &( "cost" ) ) 64)

noncomputable def matrixChainMinCost_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (result : Int) ,
forall (PreH1 : (MatrixChainOptimalCost dimensions_l matrix_count result)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
|--
  “ (MatrixChainOptimalCost dimensions_l matrix_count result) ”
  &&  (intArray.full dimensions (matrix_count + 1) dimensions_l)

noncomputable def matrixChainMinCost_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < (matrix_count * matrix_count))) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= (matrix_count * matrix_count))) (PreH7 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH10 : (((@Zlength Int) (cost_l)) = i)) (PreH11 : ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.seg ( &( "cost" ) ) (0 : Int) i cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) i (matrix_count * matrix_count))
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (i < (matrix_count * matrix_count)) ” &&
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= (matrix_count * matrix_count)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ (((@Zlength Int) (cost_l)) = i) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) cost_l) ”
  &&  (((( &( "cost" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "cost" ) ) (i + 1) (matrix_count * matrix_count))
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.seg ( &( "cost" ) ) (0 : Int) i cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)

noncomputable def matrixChainMinCost_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((0 : Int) <= ((left * matrix_count) + left)) ” &&
  “ (((left * matrix_count) + left) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (((left + 1) * matrix_count) + right)) ” &&
  “ ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (left + 1)) ” &&
  “ ((left + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int))) ” &&
  “ ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int))) ” &&
  “ ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000) ” &&
  “ (1 <= (Znth left dimensions_l (0 : Int))) ” &&
  “ ((Znth left dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (left + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (left + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (right + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (right + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) ”
  &&  (((( &( "cost" ) ) + (((left * matrix_count) + left) * sizeof(INT)))) # Int |-> ((Znth ((left * matrix_count) + left) cost_l (0 : Int))))
  ** (intArray.missing_i ( &( "cost" ) ) ((left * matrix_count) + left) (0 : Int) (matrix_count * matrix_count) cost_l)
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)

noncomputable def matrixChainMinCost_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((0 : Int) <= ((left * matrix_count) + left)) ” &&
  “ (((left * matrix_count) + left) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (((left + 1) * matrix_count) + right)) ” &&
  “ ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (left + 1)) ” &&
  “ ((left + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int))) ” &&
  “ ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int))) ” &&
  “ ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000) ” &&
  “ (1 <= (Znth left dimensions_l (0 : Int))) ” &&
  “ ((Znth left dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (left + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (left + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (right + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (right + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) ”
  &&  (((( &( "cost" ) ) + ((((left + 1) * matrix_count) + right) * sizeof(INT)))) # Int |-> ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int))))
  ** (intArray.missing_i ( &( "cost" ) ) (((left + 1) * matrix_count) + right) (0 : Int) (matrix_count * matrix_count) cost_l)
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)

noncomputable def matrixChainMinCost_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((0 : Int) <= ((left * matrix_count) + left)) ” &&
  “ (((left * matrix_count) + left) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (((left + 1) * matrix_count) + right)) ” &&
  “ ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (left + 1)) ” &&
  “ ((left + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int))) ” &&
  “ ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int))) ” &&
  “ ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000) ” &&
  “ (1 <= (Znth left dimensions_l (0 : Int))) ” &&
  “ ((Znth left dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (left + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (left + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (right + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (right + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) ”
  &&  (((dimensions + (left * sizeof(INT)))) # Int |-> ((Znth left dimensions_l (0 : Int))))
  ** (intArray.missing_i dimensions left (0 : Int) (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)

noncomputable def matrixChainMinCost_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((0 : Int) <= ((left * matrix_count) + left)) ” &&
  “ (((left * matrix_count) + left) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (((left + 1) * matrix_count) + right)) ” &&
  “ ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (left + 1)) ” &&
  “ ((left + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int))) ” &&
  “ ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int))) ” &&
  “ ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000) ” &&
  “ (1 <= (Znth left dimensions_l (0 : Int))) ” &&
  “ ((Znth left dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (left + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (left + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (right + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (right + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) ”
  &&  (((dimensions + ((left + 1) * sizeof(INT)))) # Int |-> ((Znth (left + 1) dimensions_l (0 : Int))))
  ** (intArray.missing_i dimensions (left + 1) (0 : Int) (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)

noncomputable def matrixChainMinCost_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= ((left * matrix_count) + left))) (PreH11 : (((left * matrix_count) + left) < (matrix_count * matrix_count))) (PreH12 : ((0 : Int) <= (((left + 1) * matrix_count) + right))) (PreH13 : ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left < (matrix_count + 1))) (PreH16 : ((0 : Int) <= (left + 1))) (PreH17 : ((left + 1) < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (right + 1))) (PreH19 : ((right + 1) < (matrix_count + 1))) (PreH20 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH21 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH22 : ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int)))) (PreH23 : ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000)) (PreH24 : ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH25 : ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH26 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH27 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH28 : (1 <= (Znth (left + 1) dimensions_l (0 : Int)))) (PreH29 : ((Znth (left + 1) dimensions_l (0 : Int)) <= 100)) (PreH30 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH31 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH32 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH37 : (1 <= chain_length)) (PreH38 : (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((0 : Int) <= ((left * matrix_count) + left)) ” &&
  “ (((left * matrix_count) + left) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (((left + 1) * matrix_count) + right)) ” &&
  “ ((((left + 1) * matrix_count) + right) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (left + 1)) ” &&
  “ ((left + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (Znth ((left * matrix_count) + left) cost_l (0 : Int))) ” &&
  “ ((Znth ((left * matrix_count) + left) cost_l (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int))) ” &&
  “ ((Znth (((left + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000) ” &&
  “ (1 <= (Znth left dimensions_l (0 : Int))) ” &&
  “ ((Znth left dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (left + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (left + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (right + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (right + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainLeftComplete dimensions_l cost_l matrix_count chain_length left) ”
  &&  (((dimensions + ((right + 1) * sizeof(INT)))) # Int |-> ((Znth (right + 1) dimensions_l (0 : Int))))
  ** (intArray.missing_i dimensions (right + 1) (0 : Int) (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)

noncomputable def matrixChainMinCost_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((left + 1) <= split) ” &&
  “ (split < right) ” &&
  “ ((0 : Int) <= ((left * matrix_count) + split)) ” &&
  “ (((left * matrix_count) + split) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (((split + 1) * matrix_count) + right)) ” &&
  “ ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (split + 1)) ” &&
  “ ((split + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7000000) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int))) ” &&
  “ ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int))) ” &&
  “ ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000) ” &&
  “ (1 <= (Znth left dimensions_l (0 : Int))) ” &&
  “ ((Znth left dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (split + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (split + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (right + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (right + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) ”
  &&  (((( &( "cost" ) ) + (((left * matrix_count) + split) * sizeof(INT)))) # Int |-> ((Znth ((left * matrix_count) + split) cost_l (0 : Int))))
  ** (intArray.missing_i ( &( "cost" ) ) ((left * matrix_count) + split) (0 : Int) (matrix_count * matrix_count) cost_l)
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)

noncomputable def matrixChainMinCost_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((left + 1) <= split) ” &&
  “ (split < right) ” &&
  “ ((0 : Int) <= ((left * matrix_count) + split)) ” &&
  “ (((left * matrix_count) + split) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (((split + 1) * matrix_count) + right)) ” &&
  “ ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (split + 1)) ” &&
  “ ((split + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7000000) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int))) ” &&
  “ ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int))) ” &&
  “ ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000) ” &&
  “ (1 <= (Znth left dimensions_l (0 : Int))) ” &&
  “ ((Znth left dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (split + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (split + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (right + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (right + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) ”
  &&  (((( &( "cost" ) ) + ((((split + 1) * matrix_count) + right) * sizeof(INT)))) # Int |-> ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int))))
  ** (intArray.missing_i ( &( "cost" ) ) (((split + 1) * matrix_count) + right) (0 : Int) (matrix_count * matrix_count) cost_l)
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)

noncomputable def matrixChainMinCost_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((left + 1) <= split) ” &&
  “ (split < right) ” &&
  “ ((0 : Int) <= ((left * matrix_count) + split)) ” &&
  “ (((left * matrix_count) + split) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (((split + 1) * matrix_count) + right)) ” &&
  “ ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (split + 1)) ” &&
  “ ((split + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7000000) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int))) ” &&
  “ ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int))) ” &&
  “ ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000) ” &&
  “ (1 <= (Znth left dimensions_l (0 : Int))) ” &&
  “ ((Znth left dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (split + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (split + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (right + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (right + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) ”
  &&  (((dimensions + (left * sizeof(INT)))) # Int |-> ((Znth left dimensions_l (0 : Int))))
  ** (intArray.missing_i dimensions left (0 : Int) (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)

noncomputable def matrixChainMinCost_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((left + 1) <= split) ” &&
  “ (split < right) ” &&
  “ ((0 : Int) <= ((left * matrix_count) + split)) ” &&
  “ (((left * matrix_count) + split) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (((split + 1) * matrix_count) + right)) ” &&
  “ ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (split + 1)) ” &&
  “ ((split + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7000000) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int))) ” &&
  “ ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int))) ” &&
  “ ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000) ” &&
  “ (1 <= (Znth left dimensions_l (0 : Int))) ” &&
  “ ((Znth left dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (split + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (split + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (right + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (right + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) ”
  &&  (((dimensions + ((split + 1) * sizeof(INT)))) # Int |-> ((Znth (split + 1) dimensions_l (0 : Int))))
  ** (intArray.missing_i dimensions (split + 1) (0 : Int) (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)

noncomputable def matrixChainMinCost_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (split : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((left + 1) <= split)) (PreH11 : (split < right)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + split))) (PreH13 : (((left * matrix_count) + split) < (matrix_count * matrix_count))) (PreH14 : ((0 : Int) <= (((split + 1) * matrix_count) + right))) (PreH15 : ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count))) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left < (matrix_count + 1))) (PreH18 : ((0 : Int) <= (split + 1))) (PreH19 : ((split + 1) < (matrix_count + 1))) (PreH20 : ((0 : Int) <= (right + 1))) (PreH21 : ((right + 1) < (matrix_count + 1))) (PreH22 : ((0 : Int) <= best)) (PreH23 : (best <= 7000000)) (PreH24 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH25 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH26 : ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int)))) (PreH27 : ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000)) (PreH28 : ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)))) (PreH29 : ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000)) (PreH30 : (1 <= (Znth left dimensions_l (0 : Int)))) (PreH31 : ((Znth left dimensions_l (0 : Int)) <= 100)) (PreH32 : (1 <= (Znth (split + 1) dimensions_l (0 : Int)))) (PreH33 : ((Znth (split + 1) dimensions_l (0 : Int)) <= 100)) (PreH34 : (1 <= (Znth (right + 1) dimensions_l (0 : Int)))) (PreH35 : ((Znth (right + 1) dimensions_l (0 : Int)) <= 100)) (PreH36 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH39 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH40 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH41 : (1 <= chain_length)) (PreH42 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((left + 1) <= split) ” &&
  “ (split < right) ” &&
  “ ((0 : Int) <= ((left * matrix_count) + split)) ” &&
  “ (((left * matrix_count) + split) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (((split + 1) * matrix_count) + right)) ” &&
  “ ((((split + 1) * matrix_count) + right) < (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (split + 1)) ” &&
  “ ((split + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= (right + 1)) ” &&
  “ ((right + 1) < (matrix_count + 1)) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7000000) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count)) ” &&
  “ ((0 : Int) <= (Znth ((left * matrix_count) + split) cost_l (0 : Int))) ” &&
  “ ((Znth ((left * matrix_count) + split) cost_l (0 : Int)) <= 7000000) ” &&
  “ ((0 : Int) <= (Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int))) ” &&
  “ ((Znth (((split + 1) * matrix_count) + right) cost_l (0 : Int)) <= 7000000) ” &&
  “ (1 <= (Znth left dimensions_l (0 : Int))) ” &&
  “ ((Znth left dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (split + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (split + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (1 <= (Znth (right + 1) dimensions_l (0 : Int))) ” &&
  “ ((Znth (right + 1) dimensions_l (0 : Int)) <= 100) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left split best) ”
  &&  (((dimensions + ((right + 1) * sizeof(INT)))) # Int |-> ((Znth (right + 1) dimensions_l (0 : Int))))
  ** (intArray.missing_i dimensions (right + 1) (0 : Int) (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)

noncomputable def matrixChainMinCost_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) (left : Int) (right : Int) (best : Int) ,
forall (PreH1 : (1 <= matrix_count)) (PreH2 : (matrix_count <= 8)) (PreH3 : (2 <= chain_length)) (PreH4 : (chain_length <= matrix_count)) (PreH5 : ((0 : Int) <= left)) (PreH6 : ((left + chain_length) <= matrix_count)) (PreH7 : (right = ((left + chain_length) - 1))) (PreH8 : (left < right)) (PreH9 : (right < matrix_count)) (PreH10 : ((0 : Int) <= best)) (PreH11 : (best <= 7000000)) (PreH12 : ((0 : Int) <= ((left * matrix_count) + right))) (PreH13 : (((left * matrix_count) + right) < (matrix_count * matrix_count))) (PreH14 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH15 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH16 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH18 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH21 : (1 <= chain_length)) (PreH22 : (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best)) (PreH23 : (MatrixChainIntervalMinimum dimensions_l left right best)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= matrix_count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + chain_length) <= matrix_count) ” &&
  “ (right = ((left + chain_length) - 1)) ” &&
  “ (left < right) ” &&
  “ (right < matrix_count) ” &&
  “ ((0 : Int) <= best) ” &&
  “ (best <= 7000000) ” &&
  “ ((0 : Int) <= ((left * matrix_count) + right)) ” &&
  “ (((left * matrix_count) + right) < (matrix_count * matrix_count)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainSplitMinimum dimensions_l cost_l matrix_count matrix_count chain_length left right best) ” &&
  “ (MatrixChainIntervalMinimum dimensions_l left right best) ”
  &&  (((( &( "cost" ) ) + (((left * matrix_count) + right) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "cost" ) ) ((left * matrix_count) + right) (0 : Int) (matrix_count * matrix_count) cost_l)
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)

noncomputable def matrixChainMinCost_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dimensions_l : (List Int)) (dimensions : Int) (matrix_count : Int) (cost_l : (List Int)) (chain_length : Int) ,
forall (PreH1 : (chain_length > matrix_count)) (PreH2 : (1 <= matrix_count)) (PreH3 : (matrix_count <= 8)) (PreH4 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH5 : (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count))) (PreH6 : (2 <= chain_length)) (PreH7 : (chain_length <= (matrix_count + 1))) (PreH8 : (((@Zlength Int) (dimensions_l)) = (matrix_count + 1))) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l)) (PreH13 : (1 <= chain_length)) (PreH14 : (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length)) ,
  (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.full ( &( "cost" ) ) (matrix_count * matrix_count) cost_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)
|--
  “ (chain_length > matrix_count) ” &&
  “ (1 <= matrix_count) ” &&
  “ (matrix_count <= 8) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (cost_l)) = (matrix_count * matrix_count)) ” &&
  “ (2 <= chain_length) ” &&
  “ (chain_length <= (matrix_count + 1)) ” &&
  “ (((@Zlength Int) (dimensions_l)) = (matrix_count + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) dimensions_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) dimensions_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) cost_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (7000000)) cost_l) ” &&
  “ (1 <= chain_length) ” &&
  “ (MatrixChainLengthsComplete dimensions_l cost_l matrix_count chain_length) ”
  &&  (((( &( "cost" ) ) + ((matrix_count - 1) * sizeof(INT)))) # Int |-> ((Znth (matrix_count - 1) cost_l (0 : Int))))
  ** (intArray.missing_i ( &( "cost" ) ) (matrix_count - 1) (0 : Int) (matrix_count * matrix_count) cost_l)
  ** (intArray.full dimensions (matrix_count + 1) dimensions_l)
  ** (intArray.undef_seg ( &( "cost" ) ) (matrix_count * matrix_count) 64)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_matrixChainMinCost_safety_wit_1 : matrixChainMinCost_safety_wit_1 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_2 : matrixChainMinCost_safety_wit_2 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_3 : matrixChainMinCost_safety_wit_3 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_4 : matrixChainMinCost_safety_wit_4 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_5 : matrixChainMinCost_safety_wit_5 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_6 : matrixChainMinCost_safety_wit_6 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_7 : matrixChainMinCost_safety_wit_7 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_8 : matrixChainMinCost_safety_wit_8 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_9 : matrixChainMinCost_safety_wit_9 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_10 : matrixChainMinCost_safety_wit_10 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_11 : matrixChainMinCost_safety_wit_11 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_12 : matrixChainMinCost_safety_wit_12 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_13 : matrixChainMinCost_safety_wit_13 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_14 : matrixChainMinCost_safety_wit_14 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_15 : matrixChainMinCost_safety_wit_15 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_16 : matrixChainMinCost_safety_wit_16 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_17 : matrixChainMinCost_safety_wit_17 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_18 : matrixChainMinCost_safety_wit_18 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_19 : matrixChainMinCost_safety_wit_19 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_20 : matrixChainMinCost_safety_wit_20 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_21 : matrixChainMinCost_safety_wit_21 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_22 : matrixChainMinCost_safety_wit_22 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_23 : matrixChainMinCost_safety_wit_23 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_24 : matrixChainMinCost_safety_wit_24 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_25 : matrixChainMinCost_safety_wit_25 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_26 : matrixChainMinCost_safety_wit_26 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_27 : matrixChainMinCost_safety_wit_27 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_28 : matrixChainMinCost_safety_wit_28 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_29 : matrixChainMinCost_safety_wit_29 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_30 : matrixChainMinCost_safety_wit_30 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_31 : matrixChainMinCost_safety_wit_31 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_32 : matrixChainMinCost_safety_wit_32 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_33 : matrixChainMinCost_safety_wit_33 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_34 : matrixChainMinCost_safety_wit_34 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_35 : matrixChainMinCost_safety_wit_35 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_36 : matrixChainMinCost_safety_wit_36 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_37 : matrixChainMinCost_safety_wit_37 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_38 : matrixChainMinCost_safety_wit_38 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_39 : matrixChainMinCost_safety_wit_39 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_40 : matrixChainMinCost_safety_wit_40 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_41 : matrixChainMinCost_safety_wit_41 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_42 : matrixChainMinCost_safety_wit_42 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_43 : matrixChainMinCost_safety_wit_43 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_44 : matrixChainMinCost_safety_wit_44 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_45 : matrixChainMinCost_safety_wit_45 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_46 : matrixChainMinCost_safety_wit_46 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_47 : matrixChainMinCost_safety_wit_47 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_48 : matrixChainMinCost_safety_wit_48 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_49 : matrixChainMinCost_safety_wit_49 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_50 : matrixChainMinCost_safety_wit_50 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_51 : matrixChainMinCost_safety_wit_51 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_52 : matrixChainMinCost_safety_wit_52 (programVariables := programVariables)
  proof_of_matrixChainMinCost_safety_wit_53 : matrixChainMinCost_safety_wit_53 (programVariables := programVariables)
  proof_of_matrixChainMinCost_return_wit_1 : matrixChainMinCost_return_wit_1 (programVariables := programVariables)
  proof_of_matrixChainMinCost_partial_solve_wit_1 : matrixChainMinCost_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_matrixChainMinCost_partial_solve_wit_2 : matrixChainMinCost_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_matrixChainMinCost_partial_solve_wit_3 : matrixChainMinCost_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_matrixChainMinCost_partial_solve_wit_4 : matrixChainMinCost_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_matrixChainMinCost_partial_solve_wit_5 : matrixChainMinCost_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_matrixChainMinCost_partial_solve_wit_6 : matrixChainMinCost_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_matrixChainMinCost_partial_solve_wit_7 : matrixChainMinCost_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_matrixChainMinCost_partial_solve_wit_8 : matrixChainMinCost_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_matrixChainMinCost_partial_solve_wit_9 : matrixChainMinCost_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_matrixChainMinCost_partial_solve_wit_10 : matrixChainMinCost_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_matrixChainMinCost_partial_solve_wit_11 : matrixChainMinCost_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_matrixChainMinCost_partial_solve_wit_12 : matrixChainMinCost_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_matrixChainMinCost_partial_solve_wit_13 : matrixChainMinCost_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_matrixChainMinCost_entail_wit_1 : matrixChainMinCost_entail_wit_1 (programVariables := programVariables)
  proof_of_matrixChainMinCost_entail_wit_2 : matrixChainMinCost_entail_wit_2 (programVariables := programVariables)
  proof_of_matrixChainMinCost_entail_wit_3 : matrixChainMinCost_entail_wit_3 (programVariables := programVariables)
  proof_of_matrixChainMinCost_entail_wit_4 : matrixChainMinCost_entail_wit_4 (programVariables := programVariables)
  proof_of_matrixChainMinCost_entail_wit_5 : matrixChainMinCost_entail_wit_5 (programVariables := programVariables)
  proof_of_matrixChainMinCost_entail_wit_6 : matrixChainMinCost_entail_wit_6 (programVariables := programVariables)
  proof_of_matrixChainMinCost_entail_wit_7 : matrixChainMinCost_entail_wit_7 (programVariables := programVariables)
  proof_of_matrixChainMinCost_entail_wit_8 : matrixChainMinCost_entail_wit_8 (programVariables := programVariables)
  proof_of_matrixChainMinCost_entail_wit_9_1 : matrixChainMinCost_entail_wit_9_1 (programVariables := programVariables)
  proof_of_matrixChainMinCost_entail_wit_9_2 : matrixChainMinCost_entail_wit_9_2 (programVariables := programVariables)
  proof_of_matrixChainMinCost_entail_wit_10 : matrixChainMinCost_entail_wit_10 (programVariables := programVariables)
  proof_of_matrixChainMinCost_entail_wit_11 : matrixChainMinCost_entail_wit_11 (programVariables := programVariables)
  proof_of_matrixChainMinCost_entail_wit_12 : matrixChainMinCost_entail_wit_12 (programVariables := programVariables)
  proof_of_matrixChainMinCost_entail_wit_13 : matrixChainMinCost_entail_wit_13 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.matrix_chain_multiplication.matrix_chain_multiplication_goal
