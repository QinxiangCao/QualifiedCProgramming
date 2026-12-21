import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program
import SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program
open SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance multiple_knapsack_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def multipleKnapsack_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (capacity <= 1000)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (values_l)) = n)) (PreH7 : (((@Zlength Int) (counts_l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "q_val" ) ) 1001)
  ** (intArray.undef_full ( &( "q_idx" ) ) 1001)
  ** (intArray.undef_full ( &( "old" ) ) 1001)
  ** (intArray.undef_full ( &( "dp" ) ) 1001)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multipleKnapsack_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) j dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) j 1001)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) j old0)
  ** (intArray.undef_seg ( &( "old" ) ) j 1001)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) j qidx0)
  ** (intArray.undef_seg ( &( "q_idx" ) ) j 1001)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) j qval0)
  ** (intArray.undef_seg ( &( "q_val" ) ) j 1001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multipleKnapsack_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) 1001)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) j old0)
  ** (intArray.undef_seg ( &( "old" ) ) j 1001)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) j qidx0)
  ** (intArray.undef_seg ( &( "q_idx" ) ) j 1001)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) j qval0)
  ** (intArray.undef_seg ( &( "q_val" ) ) j 1001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multipleKnapsack_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.seg ( &( "old" ) ) (0 : Int) (j + 1) (old0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "old" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) 1001)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) j qidx0)
  ** (intArray.undef_seg ( &( "q_idx" ) ) j 1001)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) j qval0)
  ** (intArray.undef_seg ( &( "q_val" ) ) j 1001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multipleKnapsack_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.seg ( &( "q_idx" ) ) (0 : Int) (j + 1) (qidx0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "q_idx" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) (j + 1) (old0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "old" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) 1001)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) j qval0)
  ** (intArray.undef_seg ( &( "q_val" ) ) j 1001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multipleKnapsack_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.seg ( &( "q_val" ) ) (0 : Int) (j + 1) (qval0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "q_val" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) (j + 1) (qidx0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "q_idx" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) (j + 1) (old0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "old" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) 1001)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def multipleKnapsack_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.seg ( &( "q_val" ) ) (0 : Int) (j + 1) (qval0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "q_val" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) (j + 1) (qidx0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "q_idx" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) (j + 1) (old0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "old" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) 1001)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def multipleKnapsack_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) j dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) j 1001)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) j old0)
  ** (intArray.undef_seg ( &( "old" ) ) j 1001)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) j qidx0)
  ** (intArray.undef_seg ( &( "q_idx" ) ) j 1001)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) j qval0)
  ** (intArray.undef_seg ( &( "q_val" ) ) j 1001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multipleKnapsack_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multipleKnapsack_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "old" ) ) (capacity + 1) ((@replace_Znth Int) (j) ((Znth j dp_l (0 : Int))) (old_l)))
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def multipleKnapsack_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "old" ) ) (capacity + 1) ((@replace_Znth Int) (j) ((Znth j dp_l (0 : Int))) (old_l)))
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def multipleKnapsack_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((( &( "r" ) )) # Int |->_)
  ** (intArray.full counts n counts_l)
  ** ((( &( "cnt" ) )) # Int |-> ((Znth i counts_l (0 : Int))))
  ** (intArray.full values n values_l)
  ** ((( &( "v" ) )) # Int |-> ((Znth i values_l (0 : Int))))
  ** (intArray.full weights n weights_l)
  ** ((( &( "w" ) )) # Int |-> ((Znth i weights_l (0 : Int))))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multipleKnapsack_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (w : Int) (v : Int) (cnt : Int) (r : Int) ,
forall (PreH1 : (r > capacity)) (PreH2 : (r < w)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (w = (Znth i weights_l (0 : Int)))) (PreH17 : (v = (Znth i values_l (0 : Int)))) (PreH18 : (cnt = (Znth i counts_l (0 : Int)))) (PreH19 : (1 <= w)) (PreH20 : (w <= (capacity + 1))) (PreH21 : ((0 : Int) <= v)) (PreH22 : (v <= 1000)) (PreH23 : ((0 : Int) <= cnt)) (PreH24 : (cnt <= capacity)) (PreH25 : ((0 : Int) <= r)) (PreH26 : (r <= w)) (PreH27 : (r <= (capacity + 1))) (PreH28 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH31 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH32 : (MKItemResidueProgressSemantics old_l dp_l r w v cnt capacity)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ False ”

noncomputable def multipleKnapsack_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (w : Int) (v : Int) (cnt : Int) (r : Int) ,
forall (PreH1 : (r <= capacity)) (PreH2 : (r < w)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (w = (Znth i weights_l (0 : Int)))) (PreH17 : (v = (Znth i values_l (0 : Int)))) (PreH18 : (cnt = (Znth i counts_l (0 : Int)))) (PreH19 : (1 <= w)) (PreH20 : (w <= (capacity + 1))) (PreH21 : ((0 : Int) <= v)) (PreH22 : (v <= 1000)) (PreH23 : ((0 : Int) <= cnt)) (PreH24 : (cnt <= capacity)) (PreH25 : ((0 : Int) <= r)) (PreH26 : (r <= w)) (PreH27 : (r <= (capacity + 1))) (PreH28 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH31 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH32 : (MKItemResidueProgressSemantics old_l dp_l r w v cnt capacity)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((( &( "head" ) )) # Int |->_)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multipleKnapsack_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (w : Int) (v : Int) (cnt : Int) (r : Int) ,
forall (PreH1 : (r <= capacity)) (PreH2 : (r < w)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (w = (Znth i weights_l (0 : Int)))) (PreH17 : (v = (Znth i values_l (0 : Int)))) (PreH18 : (cnt = (Znth i counts_l (0 : Int)))) (PreH19 : (1 <= w)) (PreH20 : (w <= (capacity + 1))) (PreH21 : ((0 : Int) <= v)) (PreH22 : (v <= 1000)) (PreH23 : ((0 : Int) <= cnt)) (PreH24 : (cnt <= capacity)) (PreH25 : ((0 : Int) <= r)) (PreH26 : (r <= w)) (PreH27 : (r <= (capacity + 1))) (PreH28 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH31 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH32 : (MKItemResidueProgressSemantics old_l dp_l r w v cnt capacity)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((( &( "tail" ) )) # Int |->_)
  ** ((( &( "head" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multipleKnapsack_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (w : Int) (v : Int) (cnt : Int) (r : Int) ,
forall (PreH1 : (r <= capacity)) (PreH2 : (r < w)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (w = (Znth i weights_l (0 : Int)))) (PreH17 : (v = (Znth i values_l (0 : Int)))) (PreH18 : (cnt = (Znth i counts_l (0 : Int)))) (PreH19 : (1 <= w)) (PreH20 : (w <= (capacity + 1))) (PreH21 : ((0 : Int) <= v)) (PreH22 : (v <= 1000)) (PreH23 : ((0 : Int) <= cnt)) (PreH24 : (cnt <= capacity)) (PreH25 : ((0 : Int) <= r)) (PreH26 : (r <= w)) (PreH27 : (r <= (capacity + 1))) (PreH28 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH31 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH32 : (MKItemResidueProgressSemantics old_l dp_l r w v cnt capacity)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "tail" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "head" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def multipleKnapsack_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** ((( &( "current" ) )) # Int |->_)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (((Znth pos old_l (0 : Int)) - (k * v)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth pos old_l (0 : Int)) - (k * v))) ”
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** ((( &( "current" ) )) # Int |->_)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (((Znth pos old_l (0 : Int)) - (k * v)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth pos old_l (0 : Int)) - (k * v))) ”
)

noncomputable def multipleKnapsack_safety_wit_17_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** ((( &( "current" ) )) # Int |->_)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (((Znth pos old_l (0 : Int)) - (k * v)) <= INT_MAX) ”

noncomputable def multipleKnapsack_safety_wit_17_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** ((( &( "current" ) )) # Int |->_)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((INT_MIN) <= ((Znth pos old_l (0 : Int)) - (k * v))) ”

noncomputable def multipleKnapsack_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** ((( &( "current" ) )) # Int |->_)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((k * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k * v)) ”

noncomputable def multipleKnapsack_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head < tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((k - cnt) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k - cnt)) ”

noncomputable def multipleKnapsack_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth head qidx_l (0 : Int)) < (k - cnt))) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((head + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (head + 1)) ”

noncomputable def multipleKnapsack_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth head qidx_l (0 : Int)) < (k - cnt))) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def multipleKnapsack_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head < tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((tail - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (tail - 1)) ”

noncomputable def multipleKnapsack_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head < tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def multipleKnapsack_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) <= current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((tail - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (tail - 1)) ”

noncomputable def multipleKnapsack_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) <= current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def multipleKnapsack_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((tail + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (tail + 1)) ”

noncomputable def multipleKnapsack_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def multipleKnapsack_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((tail + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (tail + 1)) ”

noncomputable def multipleKnapsack_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> (tail))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def multipleKnapsack_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) ”
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) ”
)

noncomputable def multipleKnapsack_safety_wit_30_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v)) <= INT_MAX) ”

noncomputable def multipleKnapsack_safety_wit_30_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((INT_MIN) <= ((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) ”

noncomputable def multipleKnapsack_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((k * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k * v)) ”

noncomputable def multipleKnapsack_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) ”
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) ”
)

noncomputable def multipleKnapsack_safety_wit_32_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v)) <= INT_MAX) ”

noncomputable def multipleKnapsack_safety_wit_32_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((INT_MIN) <= ((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) ”

noncomputable def multipleKnapsack_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((k * v) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k * v)) ”

noncomputable def multipleKnapsack_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "dp" ) ) (capacity + 1) ((@replace_Znth Int) (pos) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)))
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def multipleKnapsack_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "dp" ) ) (capacity + 1) ((@replace_Znth Int) (pos) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)))
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def multipleKnapsack_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "dp" ) ) (capacity + 1) ((@replace_Znth Int) (pos) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)))
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def multipleKnapsack_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "dp" ) ) (capacity + 1) ((@replace_Znth Int) (pos) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)))
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "current" ) )) # Int |-> (current))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def multipleKnapsack_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "dp" ) ) (capacity + 1) ((@replace_Znth Int) (pos) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)))
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((pos + w) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos + w)) ”

noncomputable def multipleKnapsack_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "dp" ) ) (capacity + 1) ((@replace_Znth Int) (pos) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)))
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "pos" ) )) # Int |-> (pos))
  ** ((( &( "k" ) )) # Int |-> ((k + 1)))
  ** ((( &( "head" ) )) # Int |-> (head))
  ** ((( &( "tail" ) )) # Int |-> ((tail + 1)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((pos + w) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (pos + w)) ”

noncomputable def multipleKnapsack_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((r + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (r + 1)) ”

noncomputable def multipleKnapsack_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "r" ) )) # Int |-> (r))
  ** ((( &( "w" ) )) # Int |-> (w))
  ** ((( &( "v" ) )) # Int |-> (v))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def multipleKnapsack_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (w : Int) (v : Int) (cnt : Int) (r : Int) ,
forall (PreH1 : (r >= w)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (w = (Znth i weights_l (0 : Int)))) (PreH16 : (v = (Znth i values_l (0 : Int)))) (PreH17 : (cnt = (Znth i counts_l (0 : Int)))) (PreH18 : (1 <= w)) (PreH19 : (w <= (capacity + 1))) (PreH20 : ((0 : Int) <= v)) (PreH21 : (v <= 1000)) (PreH22 : ((0 : Int) <= cnt)) (PreH23 : (cnt <= capacity)) (PreH24 : ((0 : Int) <= r)) (PreH25 : (r <= w)) (PreH26 : (r <= (capacity + 1))) (PreH27 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH30 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH31 : (MKItemResidueProgressSemantics old_l dp_l r w v cnt capacity)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def multipleKnapsack_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (w : Int) (v : Int) (cnt : Int) (r : Int) ,
forall (PreH1 : (r >= w)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (w = (Znth i weights_l (0 : Int)))) (PreH16 : (v = (Znth i values_l (0 : Int)))) (PreH17 : (cnt = (Znth i counts_l (0 : Int)))) (PreH18 : (1 <= w)) (PreH19 : (w <= (capacity + 1))) (PreH20 : ((0 : Int) <= v)) (PreH21 : (v <= 1000)) (PreH22 : ((0 : Int) <= cnt)) (PreH23 : (cnt <= capacity)) (PreH24 : ((0 : Int) <= r)) (PreH25 : (r <= w)) (PreH26 : (r <= (capacity + 1))) (PreH27 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH30 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH31 : (MKItemResidueProgressSemantics old_l dp_l r w v cnt capacity)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((( &( "weights" ) )) # Ptr |-> (weights))
  ** ((( &( "values" ) )) # Ptr |-> (values))
  ** ((( &( "counts" ) )) # Ptr |-> (counts))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "capacity" ) )) # Int |-> (capacity))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def multipleKnapsack_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (capacity <= 1000)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (values_l)) = n)) (PreH7 : (((@Zlength Int) (counts_l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.undef_full ( &( "q_val" ) ) 1001)
  ** (intArray.undef_full ( &( "q_idx" ) ) 1001)
  ** (intArray.undef_full ( &( "old" ) ) 1001)
  ** (intArray.undef_full ( &( "dp" ) ) 1001)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
|--
  EX dp_l : (List Int), EX old0 : (List Int), EX qidx0 : (List Int), EX qval0 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (old0)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (qidx0)) = (0 : Int)) ” &&
  “ (((@Zlength Int) (qval0)) = (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (0 : Int) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (0 : Int) 1001)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) (0 : Int) old0)
  ** (intArray.undef_seg ( &( "old" ) ) (0 : Int) 1001)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) (0 : Int) qidx0)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (0 : Int) 1001)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) (0 : Int) qval0)
  ** (intArray.undef_seg ( &( "q_val" ) ) (0 : Int) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (capacity <= 1000)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (values_l)) = n)) (PreH7 : (((@Zlength Int) (counts_l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (capacity <= 1000)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (values_l)) = n)) (PreH7 : (((@Zlength Int) (counts_l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((@Eq Int) ((0 : Int))) (@List.nil Int))

noncomputable def multipleKnapsack_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (capacity <= 1000)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (values_l)) = n)) (PreH7 : (((@Zlength Int) (counts_l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def multipleKnapsack_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (capacity <= 1000)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (values_l)) = n)) (PreH7 : (((@Zlength Int) (counts_l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def multipleKnapsack_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (capacity <= 1000)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (values_l)) = n)) (PreH7 : (((@Zlength Int) (counts_l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def multipleKnapsack_entail_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 1000)) (PreH3 : ((0 : Int) <= capacity)) (PreH4 : (capacity <= 1000)) (PreH5 : (((@Zlength Int) (weights_l)) = n)) (PreH6 : (((@Zlength Int) (values_l)) = n)) (PreH7 : (((@Zlength Int) (counts_l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH9 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def multipleKnapsack_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.seg ( &( "q_val" ) ) (0 : Int) (j + 1) (qval0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "q_val" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) (j + 1) (qidx0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "q_idx" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) (j + 1) (old0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "old" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) 1001)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
|--
  EX dp_l_2 : (List Int), EX old0_2 : (List Int), EX qidx0_2 : (List Int), EX qval0_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (j + 1)) ” &&
  “ (((@Zlength Int) (old0_2)) = (j + 1)) ” &&
  “ (((@Zlength Int) (qidx0_2)) = (j + 1)) ” &&
  “ (((@Zlength Int) (qval0_2)) = (j + 1)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) (j + 1) old0_2)
  ** (intArray.undef_seg ( &( "old" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) (j + 1) qidx0_2)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) (j + 1) qval0_2)
  ** (intArray.undef_seg ( &( "q_val" ) ) (j + 1) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) (dp_l ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((qval0 ++ ((0 : Int) :: (@List.nil Int))))) = (j + 1)) ” &&
  “ (((@Zlength Int) ((qidx0 ++ ((0 : Int) :: (@List.nil Int))))) = (j + 1)) ” &&
  “ (((@Zlength Int) ((old0 ++ ((0 : Int) :: (@List.nil Int))))) = (j + 1)) ” &&
  “ (((@Zlength Int) ((dp_l ++ ((0 : Int) :: (@List.nil Int))))) = (j + 1)) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((@Eq Int) ((0 : Int))) (dp_l ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def multipleKnapsack_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((@Zlength Int) ((qval0 ++ ((0 : Int) :: (@List.nil Int))))) = (j + 1))

noncomputable def multipleKnapsack_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((@Zlength Int) ((qidx0 ++ ((0 : Int) :: (@List.nil Int))))) = (j + 1))

noncomputable def multipleKnapsack_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((@Zlength Int) ((old0 ++ ((0 : Int) :: (@List.nil Int))))) = (j + 1))

noncomputable def multipleKnapsack_entail_wit_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((@Zlength Int) ((dp_l ++ ((0 : Int) :: (@List.nil Int))))) = (j + 1))

noncomputable def multipleKnapsack_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) j dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) j 1001)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) j old0)
  ** (intArray.undef_seg ( &( "old" ) ) j 1001)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) j qidx0)
  ** (intArray.undef_seg ( &( "q_idx" ) ) j 1001)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) j qval0)
  ** (intArray.undef_seg ( &( "q_val" ) ) j 1001)
|--
  EX dp_l_2 : (List Int), EX old_l : (List Int), EX qidx_l : (List Int), EX qval_l : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l (0 : Int) capacity dp_l_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ (MKDPTableSemantics weights_l values_l counts_l (0 : Int) capacity dp_l) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKDPTableSemantics weights_l values_l counts_l (0 : Int) capacity dp_l)

noncomputable def multipleKnapsack_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  EX dp_l_2 : (List Int), EX old_l_2 : (List Int), EX qidx_l_2 : (List Int), EX qval_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l_2)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l_2) ” &&
  “ (MKCopyPrefixSemantics dp_l_2 old_l_2 (0 : Int)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l_2)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l_2)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l_2)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ (MKCopyPrefixSemantics dp_l old_l (0 : Int)) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKCopyPrefixSemantics dp_l old_l (0 : Int))

noncomputable def multipleKnapsack_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "old" ) ) (capacity + 1) ((@replace_Znth Int) (j) ((Znth j dp_l (0 : Int))) (old_l)))
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  EX dp_l_2 : (List Int), EX old_l_2 : (List Int), EX qidx_l_2 : (List Int), EX qval_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l_2)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l_2) ” &&
  “ (MKCopyPrefixSemantics dp_l_2 old_l_2 (j + 1)) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l_2)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l_2)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l_2)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ (MKCopyPrefixSemantics dp_l ((@replace_Znth Int) (j) ((Znth j dp_l (0 : Int))) (old_l)) (j + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (j) ((Znth j dp_l (0 : Int))) (old_l)))) = (capacity + 1)) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKCopyPrefixSemantics dp_l ((@replace_Znth Int) (j) ((Znth j dp_l (0 : Int))) (old_l)) (j + 1))

noncomputable def multipleKnapsack_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((@Zlength Int) (((@replace_Znth Int) (j) ((Znth j dp_l (0 : Int))) (old_l)))) = (capacity + 1))

noncomputable def multipleKnapsack_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full counts n counts_l)
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  EX dp_l_2 : (List Int), EX old_l_2 : (List Int), EX qidx_l_2 : (List Int), EX qval_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l_2)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((Znth i weights_l (0 : Int)) = (Znth i weights_l (0 : Int))) ” &&
  “ ((Znth i values_l (0 : Int)) = (Znth i values_l (0 : Int))) ” &&
  “ ((Znth i counts_l (0 : Int)) = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= (Znth i weights_l (0 : Int))) ” &&
  “ ((Znth i weights_l (0 : Int)) <= (capacity + 1)) ” &&
  “ ((0 : Int) <= (Znth i values_l (0 : Int))) ” &&
  “ ((Znth i values_l (0 : Int)) <= 1000) ” &&
  “ ((0 : Int) <= (Znth i counts_l (0 : Int))) ” &&
  “ ((Znth i counts_l (0 : Int)) <= capacity) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (Znth i weights_l (0 : Int))) ” &&
  “ ((0 : Int) <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l_2) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l_2 (Znth i weights_l (0 : Int)) (Znth i values_l (0 : Int)) (Znth i counts_l (0 : Int)) capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResidueProgressSemantics old_l_2 dp_l_2 (0 : Int) (Znth i weights_l (0 : Int)) (Znth i values_l (0 : Int)) (Znth i counts_l (0 : Int)) capacity) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l_2)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l_2)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l_2)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ (MKItemResidueProgressSemantics old_l dp_l (0 : Int) (Znth i weights_l (0 : Int)) (Znth i values_l (0 : Int)) (Znth i counts_l (0 : Int)) capacity) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l (Znth i weights_l (0 : Int)) (Znth i values_l (0 : Int)) (Znth i counts_l (0 : Int)) capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l) ” &&
  “ ((0 : Int) <= (Znth i weights_l (0 : Int))) ” &&
  “ ((Znth i counts_l (0 : Int)) <= capacity) ” &&
  “ ((0 : Int) <= (Znth i counts_l (0 : Int))) ” &&
  “ ((Znth i values_l (0 : Int)) <= 1000) ” &&
  “ ((0 : Int) <= (Znth i values_l (0 : Int))) ” &&
  “ ((Znth i weights_l (0 : Int)) <= (capacity + 1)) ” &&
  “ (1 <= (Znth i weights_l (0 : Int))) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKItemResidueProgressSemantics old_l dp_l (0 : Int) (Znth i weights_l (0 : Int)) (Znth i values_l (0 : Int)) (Znth i counts_l (0 : Int)) capacity)

noncomputable def multipleKnapsack_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l (Znth i weights_l (0 : Int)) (Znth i values_l (0 : Int)) (Znth i counts_l (0 : Int)) capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))

noncomputable def multipleKnapsack_entail_wit_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)

noncomputable def multipleKnapsack_entail_wit_6_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)

noncomputable def multipleKnapsack_entail_wit_6_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)

noncomputable def multipleKnapsack_entail_wit_6_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((0 : Int) <= (Znth i weights_l (0 : Int)))

noncomputable def multipleKnapsack_entail_wit_6_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((Znth i counts_l (0 : Int)) <= capacity)

noncomputable def multipleKnapsack_entail_wit_6_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((0 : Int) <= (Znth i counts_l (0 : Int)))

noncomputable def multipleKnapsack_entail_wit_6_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((Znth i values_l (0 : Int)) <= 1000)

noncomputable def multipleKnapsack_entail_wit_6_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((0 : Int) <= (Znth i values_l (0 : Int)))

noncomputable def multipleKnapsack_entail_wit_6_split_goal_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((Znth i weights_l (0 : Int)) <= (capacity + 1))

noncomputable def multipleKnapsack_entail_wit_6_split_goal_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (1 <= (Znth i weights_l (0 : Int)))

noncomputable def multipleKnapsack_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (w : Int) (v : Int) (cnt : Int) (r : Int) ,
forall (PreH1 : (r <= capacity)) (PreH2 : (r < w)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (w = (Znth i weights_l (0 : Int)))) (PreH17 : (v = (Znth i values_l (0 : Int)))) (PreH18 : (cnt = (Znth i counts_l (0 : Int)))) (PreH19 : (1 <= w)) (PreH20 : (w <= (capacity + 1))) (PreH21 : ((0 : Int) <= v)) (PreH22 : (v <= 1000)) (PreH23 : ((0 : Int) <= cnt)) (PreH24 : (cnt <= capacity)) (PreH25 : ((0 : Int) <= r)) (PreH26 : (r <= w)) (PreH27 : (r <= (capacity + 1))) (PreH28 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH31 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH32 : (MKItemResidueProgressSemantics old_l dp_l r w v cnt capacity)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  EX dp_l_2 : (List Int), EX old_l_2 : (List Int), EX qidx_l_2 : (List Int), EX qval_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l_2)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (r = (r + ((0 : Int) * w))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (capacity + 1)) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r <= (capacity + w)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l_2) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l_2 w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l_2 dp_l_2 r w v cnt (0 : Int) capacity) ” &&
  “ (MKQueueResultSemantics old_l_2 qidx_l_2 qval_l_2 (0 : Int) (0 : Int) r w v cnt (0 : Int) capacity) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(((0 : Int) - 1) * v)))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (qval_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (((0 : Int) - 1) * v)))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (qval_l_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l_2)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l_2)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l_2)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (w : Int) (v : Int) (cnt : Int) (r : Int) ,
forall (PreH1 : (r <= capacity)) (PreH2 : (r < w)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (w = (Znth i weights_l (0 : Int)))) (PreH17 : (v = (Znth i values_l (0 : Int)))) (PreH18 : (cnt = (Znth i counts_l (0 : Int)))) (PreH19 : (1 <= w)) (PreH20 : (w <= (capacity + 1))) (PreH21 : ((0 : Int) <= v)) (PreH22 : (v <= 1000)) (PreH23 : ((0 : Int) <= cnt)) (PreH24 : (cnt <= capacity)) (PreH25 : ((0 : Int) <= r)) (PreH26 : (r <= w)) (PreH27 : (r <= (capacity + 1))) (PreH28 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH31 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH32 : (MKItemResidueProgressSemantics old_l dp_l r w v cnt capacity)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (((0 : Int) - 1) * v)))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(((0 : Int) - 1) * v)))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (qval_l))) ” &&
  “ (MKQueueResultSemantics old_l qidx_l qval_l (0 : Int) (0 : Int) r w v cnt (0 : Int) capacity) ” &&
  “ (MKItemResiduePrefixSemantics old_l dp_l r w v cnt (0 : Int) capacity) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (w : Int) (v : Int) (cnt : Int) (r : Int) ,
forall (PreH1 : (r <= capacity)) (PreH2 : (r < w)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (w = (Znth i weights_l (0 : Int)))) (PreH17 : (v = (Znth i values_l (0 : Int)))) (PreH18 : (cnt = (Znth i counts_l (0 : Int)))) (PreH19 : (1 <= w)) (PreH20 : (w <= (capacity + 1))) (PreH21 : ((0 : Int) <= v)) (PreH22 : (v <= 1000)) (PreH23 : ((0 : Int) <= cnt)) (PreH24 : (cnt <= capacity)) (PreH25 : ((0 : Int) <= r)) (PreH26 : (r <= w)) (PreH27 : (r <= (capacity + 1))) (PreH28 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH31 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH32 : (MKItemResidueProgressSemantics old_l dp_l r w v cnt capacity)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (((0 : Int) - 1) * v)))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (qval_l)))

noncomputable def multipleKnapsack_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (w : Int) (v : Int) (cnt : Int) (r : Int) ,
forall (PreH1 : (r <= capacity)) (PreH2 : (r < w)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (w = (Znth i weights_l (0 : Int)))) (PreH17 : (v = (Znth i values_l (0 : Int)))) (PreH18 : (cnt = (Znth i counts_l (0 : Int)))) (PreH19 : (1 <= w)) (PreH20 : (w <= (capacity + 1))) (PreH21 : ((0 : Int) <= v)) (PreH22 : (v <= 1000)) (PreH23 : ((0 : Int) <= cnt)) (PreH24 : (cnt <= capacity)) (PreH25 : ((0 : Int) <= r)) (PreH26 : (r <= w)) (PreH27 : (r <= (capacity + 1))) (PreH28 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH31 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH32 : (MKItemResidueProgressSemantics old_l dp_l r w v cnt capacity)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-(((0 : Int) - 1) * v)))) ((@sublist Int) ((0 : Int)) ((0 : Int)) (qval_l)))

noncomputable def multipleKnapsack_entail_wit_7_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (w : Int) (v : Int) (cnt : Int) (r : Int) ,
forall (PreH1 : (r <= capacity)) (PreH2 : (r < w)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (w = (Znth i weights_l (0 : Int)))) (PreH17 : (v = (Znth i values_l (0 : Int)))) (PreH18 : (cnt = (Znth i counts_l (0 : Int)))) (PreH19 : (1 <= w)) (PreH20 : (w <= (capacity + 1))) (PreH21 : ((0 : Int) <= v)) (PreH22 : (v <= 1000)) (PreH23 : ((0 : Int) <= cnt)) (PreH24 : (cnt <= capacity)) (PreH25 : ((0 : Int) <= r)) (PreH26 : (r <= w)) (PreH27 : (r <= (capacity + 1))) (PreH28 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH31 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH32 : (MKItemResidueProgressSemantics old_l dp_l r w v cnt capacity)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKQueueResultSemantics old_l qidx_l qval_l (0 : Int) (0 : Int) r w v cnt (0 : Int) capacity)

noncomputable def multipleKnapsack_entail_wit_7_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (w : Int) (v : Int) (cnt : Int) (r : Int) ,
forall (PreH1 : (r <= capacity)) (PreH2 : (r < w)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : (w = (Znth i weights_l (0 : Int)))) (PreH17 : (v = (Znth i values_l (0 : Int)))) (PreH18 : (cnt = (Znth i counts_l (0 : Int)))) (PreH19 : (1 <= w)) (PreH20 : (w <= (capacity + 1))) (PreH21 : ((0 : Int) <= v)) (PreH22 : (v <= 1000)) (PreH23 : ((0 : Int) <= cnt)) (PreH24 : (cnt <= capacity)) (PreH25 : ((0 : Int) <= r)) (PreH26 : (r <= w)) (PreH27 : (r <= (capacity + 1))) (PreH28 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH29 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH30 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH31 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH32 : (MKItemResidueProgressSemantics old_l dp_l r w v cnt capacity)) (PreH33 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH34 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKItemResiduePrefixSemantics old_l dp_l r w v cnt (0 : Int) capacity)

noncomputable def multipleKnapsack_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  EX dp_l_2 : (List Int), EX old_l_2 : (List Int), EX qidx_l_2 : (List Int), EX qval_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l_2)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= capacity) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= capacity) ” &&
  “ (((Znth pos old_l (0 : Int)) - (k * v)) = ((Znth pos old_l_2 (0 : Int)) - (k * v))) ” &&
  “ ((-1000000) <= ((Znth pos old_l (0 : Int)) - (k * v))) ” &&
  “ (((Znth pos old_l (0 : Int)) - (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= (((Znth pos old_l (0 : Int)) - (k * v)) + (k * v))) ” &&
  “ ((((Znth pos old_l (0 : Int)) - (k * v)) + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= k) ” &&
  “ (tail <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l_2) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l_2 w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l_2 dp_l_2 r w v cnt k capacity) ” &&
  “ (MKQueueDropSemantics old_l_2 qidx_l_2 qval_l_2 head tail r w v cnt k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l_2)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l_2)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l_2)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k) ” &&
  “ ((((Znth (r + (k * w)) old_l (0 : Int)) - (k * v)) + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= (((Znth (r + (k * w)) old_l (0 : Int)) - (k * v)) + (k * v))) ” &&
  “ (((Znth (r + (k * w)) old_l (0 : Int)) - (k * v)) <= 1000000) ” &&
  “ ((-1000000) <= ((Znth (r + (k * w)) old_l (0 : Int)) - (k * v))) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)

noncomputable def multipleKnapsack_entail_wit_8_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((((Znth (r + (k * w)) old_l (0 : Int)) - (k * v)) + (k * v)) <= 1000000)

noncomputable def multipleKnapsack_entail_wit_8_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((0 : Int) <= (((Znth (r + (k * w)) old_l (0 : Int)) - (k * v)) + (k * v)))

noncomputable def multipleKnapsack_entail_wit_8_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((Znth (r + (k * w)) old_l (0 : Int)) - (k * v)) <= 1000000)

noncomputable def multipleKnapsack_entail_wit_8_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((-1000000) <= ((Znth (r + (k * w)) old_l (0 : Int)) - (k * v)))

noncomputable def multipleKnapsack_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth head qidx_l (0 : Int)) < (k - cnt))) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  EX dp_l_2 : (List Int), EX old_l_2 : (List Int), EX qidx_l_2 : (List Int), EX qval_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l_2)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= capacity) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= capacity) ” &&
  “ (current = ((Znth pos old_l_2 (0 : Int)) - (k * v))) ” &&
  “ ((-1000000) <= current) ” &&
  “ (current <= 1000000) ” &&
  “ ((0 : Int) <= (current + (k * v))) ” &&
  “ ((current + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= (head + 1)) ” &&
  “ ((head + 1) <= tail) ” &&
  “ (tail <= k) ” &&
  “ (tail <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l_2) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l_2 w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l_2 dp_l_2 r w v cnt k capacity) ” &&
  “ (MKQueueDropSemantics old_l_2 qidx_l_2 qval_l_2 (head + 1) tail r w v cnt k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) ((head + 1)) (tail) (qval_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) ((head + 1)) (tail) (qval_l_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l_2)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l_2)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l_2)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth head qidx_l (0 : Int)) < (k - cnt))) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) ((head + 1)) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) ((head + 1)) (tail) (qval_l))) ” &&
  “ (MKQueueDropSemantics old_l qidx_l qval_l (head + 1) tail r w v cnt k) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_9_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth head qidx_l (0 : Int)) < (k - cnt))) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) ((head + 1)) (tail) (qval_l)))

noncomputable def multipleKnapsack_entail_wit_9_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth head qidx_l (0 : Int)) < (k - cnt))) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) ((head + 1)) (tail) (qval_l)))

noncomputable def multipleKnapsack_entail_wit_9_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth head qidx_l (0 : Int)) < (k - cnt))) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKQueueDropSemantics old_l qidx_l qval_l (head + 1) tail r w v cnt k)

noncomputable def multipleKnapsack_entail_wit_10_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  EX dp_l_2 : (List Int), EX old_l_2 : (List Int), EX qidx_l_2 : (List Int), EX qval_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l_2)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= capacity) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= capacity) ” &&
  “ (current = ((Znth pos old_l_2 (0 : Int)) - (k * v))) ” &&
  “ ((-1000000) <= current) ” &&
  “ (current <= 1000000) ” &&
  “ ((0 : Int) <= (current + (k * v))) ” &&
  “ ((current + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= k) ” &&
  “ (tail <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l_2) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l_2 w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l_2 dp_l_2 r w v cnt k capacity) ” &&
  “ (MKQueuePendingSemantics old_l_2 qidx_l_2 qval_l_2 head tail r w v cnt k current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l_2)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l_2)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l_2)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_10_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))

noncomputable def multipleKnapsack_entail_wit_10_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))

noncomputable def multipleKnapsack_entail_wit_10_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)

noncomputable def multipleKnapsack_entail_wit_10_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth head qidx_l (0 : Int)) >= (k - cnt))) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  EX dp_l_2 : (List Int), EX old_l_2 : (List Int), EX qidx_l_2 : (List Int), EX qval_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l_2)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= capacity) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= capacity) ” &&
  “ (current = ((Znth pos old_l_2 (0 : Int)) - (k * v))) ” &&
  “ ((-1000000) <= current) ” &&
  “ (current <= 1000000) ” &&
  “ ((0 : Int) <= (current + (k * v))) ” &&
  “ ((current + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= k) ” &&
  “ (tail <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l_2) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l_2 w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l_2 dp_l_2 r w v cnt k capacity) ” &&
  “ (MKQueuePendingSemantics old_l_2 qidx_l_2 qval_l_2 head tail r w v cnt k current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l_2)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l_2)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l_2)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth head qidx_l (0 : Int)) >= (k - cnt))) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_10_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth head qidx_l (0 : Int)) >= (k - cnt))) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))

noncomputable def multipleKnapsack_entail_wit_10_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth head qidx_l (0 : Int)) >= (k - cnt))) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))

noncomputable def multipleKnapsack_entail_wit_10_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth head qidx_l (0 : Int)) >= (k - cnt))) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)

noncomputable def multipleKnapsack_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) <= current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  EX dp_l_2 : (List Int), EX old_l_2 : (List Int), EX qidx_l_2 : (List Int), EX qval_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l_2)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= capacity) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= capacity) ” &&
  “ (current = ((Znth pos old_l_2 (0 : Int)) - (k * v))) ” &&
  “ ((-1000000) <= current) ” &&
  “ (current <= 1000000) ” &&
  “ ((0 : Int) <= (current + (k * v))) ” &&
  “ ((current + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= (tail - 1)) ” &&
  “ ((tail - 1) <= k) ” &&
  “ ((tail - 1) <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l_2) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l_2 w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l_2 dp_l_2 r w v cnt k capacity) ” &&
  “ (MKQueuePendingSemantics old_l_2 qidx_l_2 qval_l_2 head (tail - 1) r w v cnt k current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) ((tail - 1)) (qval_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) ((tail - 1)) (qval_l_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l_2)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l_2)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l_2)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) <= current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) ((tail - 1)) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) ((tail - 1)) (qval_l))) ” &&
  “ (MKQueuePendingSemantics old_l qidx_l qval_l head (tail - 1) r w v cnt k current) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) <= current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) ((tail - 1)) (qval_l)))

noncomputable def multipleKnapsack_entail_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) <= current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) ((tail - 1)) (qval_l)))

noncomputable def multipleKnapsack_entail_wit_11_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) <= current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKQueuePendingSemantics old_l qidx_l qval_l head (tail - 1) r w v cnt k current)

noncomputable def multipleKnapsack_entail_wit_12_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "dp" ) ) (capacity + 1) ((@replace_Znth Int) (pos) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)))
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  EX dp_l_2 : (List Int), EX old_l_2 : (List Int), EX qidx_l_2 : (List Int), EX qval_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l_2)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ ((pos + w) = (r + ((k + 1) * w))) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= (capacity + 1)) ” &&
  “ ((0 : Int) <= (pos + w)) ” &&
  “ ((pos + w) <= (capacity + w)) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= (tail + 1)) ” &&
  “ ((tail + 1) <= (k + 1)) ” &&
  “ ((tail + 1) <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l_2) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l_2 w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l_2 dp_l_2 r w v cnt (k + 1) capacity) ” &&
  “ (MKQueueResultSemantics old_l_2 qidx_l_2 qval_l_2 head (tail + 1) r w v cnt (k + 1) capacity) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(((k + 1) - 1) * v)))) ((@sublist Int) (head) ((tail + 1)) (qval_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (((k + 1) - 1) * v)))) ((@sublist Int) (head) ((tail + 1)) (qval_l_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l_2)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l_2)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l_2)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (((k + 1) - 1) * v)))) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (current) (qval_l))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(((k + 1) - 1) * v)))) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (current) (qval_l))))) ” &&
  “ (MKQueueResultSemantics old_l ((@replace_Znth Int) (tail) (k) (qidx_l)) ((@replace_Znth Int) (tail) (current) (qval_l)) head (tail + 1) r w v cnt (k + 1) capacity) ” &&
  “ (MKItemResiduePrefixSemantics old_l ((@replace_Znth Int) ((r + (k * w))) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)) r w v cnt (k + 1) capacity) ” &&
  “ (((r + (k * w)) + w) = (r + ((k + 1) * w))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (tail) (current) (qval_l)))) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (tail) (k) (qidx_l)))) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((r + (k * w))) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)))) = (capacity + 1)) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_12_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (((k + 1) - 1) * v)))) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (current) (qval_l)))))

noncomputable def multipleKnapsack_entail_wit_12_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-(((k + 1) - 1) * v)))) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (current) (qval_l)))))

noncomputable def multipleKnapsack_entail_wit_12_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKQueueResultSemantics old_l ((@replace_Znth Int) (tail) (k) (qidx_l)) ((@replace_Znth Int) (tail) (current) (qval_l)) head (tail + 1) r w v cnt (k + 1) capacity)

noncomputable def multipleKnapsack_entail_wit_12_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKItemResiduePrefixSemantics old_l ((@replace_Znth Int) ((r + (k * w))) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)) r w v cnt (k + 1) capacity)

noncomputable def multipleKnapsack_entail_wit_12_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((r + (k * w)) + w) = (r + ((k + 1) * w)))

noncomputable def multipleKnapsack_entail_wit_12_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((@Zlength Int) (((@replace_Znth Int) (tail) (current) (qval_l)))) = (capacity + 1))

noncomputable def multipleKnapsack_entail_wit_12_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((@Zlength Int) (((@replace_Znth Int) (tail) (k) (qidx_l)))) = (capacity + 1))

noncomputable def multipleKnapsack_entail_wit_12_1_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((@Zlength Int) (((@replace_Znth Int) ((r + (k * w))) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)))) = (capacity + 1))

noncomputable def multipleKnapsack_entail_wit_12_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "dp" ) ) (capacity + 1) ((@replace_Znth Int) (pos) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)))
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  EX dp_l_2 : (List Int), EX old_l_2 : (List Int), EX qidx_l_2 : (List Int), EX qval_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l_2)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ ((pos + w) = (r + ((k + 1) * w))) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= (capacity + 1)) ” &&
  “ ((0 : Int) <= (pos + w)) ” &&
  “ ((pos + w) <= (capacity + w)) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= (tail + 1)) ” &&
  “ ((tail + 1) <= (k + 1)) ” &&
  “ ((tail + 1) <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l_2) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l_2 w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l_2 dp_l_2 r w v cnt (k + 1) capacity) ” &&
  “ (MKQueueResultSemantics old_l_2 qidx_l_2 qval_l_2 head (tail + 1) r w v cnt (k + 1) capacity) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(((k + 1) - 1) * v)))) ((@sublist Int) (head) ((tail + 1)) (qval_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (((k + 1) - 1) * v)))) ((@sublist Int) (head) ((tail + 1)) (qval_l_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l_2)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l_2)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l_2)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (((k + 1) - 1) * v)))) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (current) (qval_l))))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(((k + 1) - 1) * v)))) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (current) (qval_l))))) ” &&
  “ (MKQueueResultSemantics old_l ((@replace_Znth Int) (tail) (k) (qidx_l)) ((@replace_Znth Int) (tail) (current) (qval_l)) head (tail + 1) r w v cnt (k + 1) capacity) ” &&
  “ (MKItemResiduePrefixSemantics old_l ((@replace_Znth Int) ((r + (k * w))) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)) r w v cnt (k + 1) capacity) ” &&
  “ (((r + (k * w)) + w) = (r + ((k + 1) * w))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (tail) (current) (qval_l)))) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (tail) (k) (qidx_l)))) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) ((r + (k * w))) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)))) = (capacity + 1)) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_12_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (((k + 1) - 1) * v)))) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (current) (qval_l)))))

noncomputable def multipleKnapsack_entail_wit_12_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((-(((k + 1) - 1) * v)))) ((@sublist Int) (head) ((tail + 1)) (((@replace_Znth Int) (tail) (current) (qval_l)))))

noncomputable def multipleKnapsack_entail_wit_12_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKQueueResultSemantics old_l ((@replace_Znth Int) (tail) (k) (qidx_l)) ((@replace_Znth Int) (tail) (current) (qval_l)) head (tail + 1) r w v cnt (k + 1) capacity)

noncomputable def multipleKnapsack_entail_wit_12_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKItemResiduePrefixSemantics old_l ((@replace_Znth Int) ((r + (k * w))) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)) r w v cnt (k + 1) capacity)

noncomputable def multipleKnapsack_entail_wit_12_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((r + (k * w)) + w) = (r + ((k + 1) * w)))

noncomputable def multipleKnapsack_entail_wit_12_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((@Zlength Int) (((@replace_Znth Int) (tail) (current) (qval_l)))) = (capacity + 1))

noncomputable def multipleKnapsack_entail_wit_12_2_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((@Zlength Int) (((@replace_Znth Int) (tail) (k) (qidx_l)))) = (capacity + 1))

noncomputable def multipleKnapsack_entail_wit_12_2_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (((@Zlength Int) (((@replace_Znth Int) ((r + (k * w))) (((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int)) + (k * v))) (dp_l)))) = (capacity + 1))

noncomputable def multipleKnapsack_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  EX dp_l_2 : (List Int), EX old_l_2 : (List Int), EX qidx_l_2 : (List Int), EX qval_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l_2)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ ((0 : Int) <= (r + 1)) ” &&
  “ ((r + 1) <= w) ” &&
  “ ((r + 1) <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l_2) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l_2 w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResidueProgressSemantics old_l_2 dp_l_2 (r + 1) w v cnt capacity) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l_2)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l_2)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l_2)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ (MKItemResidueProgressSemantics old_l dp_l (r + 1) w v cnt capacity) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKItemResidueProgressSemantics old_l dp_l (r + 1) w v cnt capacity)

noncomputable def multipleKnapsack_entail_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (w : Int) (v : Int) (cnt : Int) (r : Int) ,
forall (PreH1 : (r >= w)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (w = (Znth i weights_l (0 : Int)))) (PreH16 : (v = (Znth i values_l (0 : Int)))) (PreH17 : (cnt = (Znth i counts_l (0 : Int)))) (PreH18 : (1 <= w)) (PreH19 : (w <= (capacity + 1))) (PreH20 : ((0 : Int) <= v)) (PreH21 : (v <= 1000)) (PreH22 : ((0 : Int) <= cnt)) (PreH23 : (cnt <= capacity)) (PreH24 : ((0 : Int) <= r)) (PreH25 : (r <= w)) (PreH26 : (r <= (capacity + 1))) (PreH27 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH30 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH31 : (MKItemResidueProgressSemantics old_l dp_l r w v cnt capacity)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  EX dp_l_2 : (List Int), EX old_l_2 : (List Int), EX qidx_l_2 : (List Int), EX qval_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l_2)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l_2)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l (i + 1) capacity dp_l_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l_2)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l_2)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l_2)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (w : Int) (v : Int) (cnt : Int) (r : Int) ,
forall (PreH1 : (r >= w)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (w = (Znth i weights_l (0 : Int)))) (PreH16 : (v = (Znth i values_l (0 : Int)))) (PreH17 : (cnt = (Znth i counts_l (0 : Int)))) (PreH18 : (1 <= w)) (PreH19 : (w <= (capacity + 1))) (PreH20 : ((0 : Int) <= v)) (PreH21 : (v <= 1000)) (PreH22 : ((0 : Int) <= cnt)) (PreH23 : (cnt <= capacity)) (PreH24 : ((0 : Int) <= r)) (PreH25 : (r <= w)) (PreH26 : (r <= (capacity + 1))) (PreH27 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH30 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH31 : (MKItemResidueProgressSemantics old_l dp_l r w v cnt capacity)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  TT && emp 
|--
  “ (MKDPTableSemantics weights_l values_l counts_l (i + 1) capacity dp_l) ”
  &&  emp
)

noncomputable def multipleKnapsack_entail_wit_14_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (w : Int) (v : Int) (cnt : Int) (r : Int) ,
forall (PreH1 : (r >= w)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : (w = (Znth i weights_l (0 : Int)))) (PreH16 : (v = (Znth i values_l (0 : Int)))) (PreH17 : (cnt = (Znth i counts_l (0 : Int)))) (PreH18 : (1 <= w)) (PreH19 : (w <= (capacity + 1))) (PreH20 : ((0 : Int) <= v)) (PreH21 : (v <= 1000)) (PreH22 : ((0 : Int) <= cnt)) (PreH23 : (cnt <= capacity)) (PreH24 : ((0 : Int) <= r)) (PreH25 : (r <= w)) (PreH26 : (r <= (capacity + 1))) (PreH27 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH30 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH31 : (MKItemResidueProgressSemantics old_l dp_l r w v cnt capacity)) (PreH32 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH33 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH34 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH35 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH36 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH37 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (MKDPTableSemantics weights_l values_l counts_l (i + 1) capacity dp_l)

noncomputable def multipleKnapsack_entail_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (MultipleKnapsackAnswer weights_l values_l counts_l capacity (Znth capacity dp_l (0 : Int))) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_full ( &( "dp" ) ) 1001)
  ** (intArray.undef_full ( &( "old" ) ) 1001)
  ** (intArray.undef_full ( &( "q_idx" ) ) 1001)
  ** (intArray.undef_full ( &( "q_val" ) ) 1001)
) ∨
(
forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (MultipleKnapsackAnswer weights_l values_l counts_l capacity (Znth capacity dp_l (0 : Int))) ”
  &&  (intArray.undef_full ( &( "dp" ) ) 1001)
  ** (intArray.undef_full ( &( "old" ) ) 1001)
  ** (intArray.undef_full ( &( "q_idx" ) ) 1001)
  ** (intArray.undef_full ( &( "q_val" ) ) 1001)
)

noncomputable def multipleKnapsack_entail_wit_15_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (MultipleKnapsackAnswer weights_l values_l counts_l capacity (Znth capacity dp_l (0 : Int))) ”

noncomputable def multipleKnapsack_entail_wit_15_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  (intArray.undef_full ( &( "dp" ) ) 1001)
  ** (intArray.undef_full ( &( "old" ) ) 1001)
  ** (intArray.undef_full ( &( "q_idx" ) ) 1001)
  ** (intArray.undef_full ( &( "q_val" ) ) 1001)

noncomputable def multipleKnapsack_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (answer : Int) ,
forall (PreH1 : (MultipleKnapsackAnswer weights_l values_l counts_l capacity answer)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
|--
  “ (MultipleKnapsackAnswer weights_l values_l counts_l capacity answer) ”
  &&  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)

noncomputable def multipleKnapsack_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) j dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) j 1001)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) j old0)
  ** (intArray.undef_seg ( &( "old" ) ) j 1001)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) j qidx0)
  ** (intArray.undef_seg ( &( "q_idx" ) ) j 1001)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) j qval0)
  ** (intArray.undef_seg ( &( "q_val" ) ) j 1001)
|--
  “ (j <= capacity) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = j) ” &&
  “ (((@Zlength Int) (old0)) = j) ” &&
  “ (((@Zlength Int) (qidx0)) = j) ” &&
  “ (((@Zlength Int) (qval0)) = j) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "dp" ) ) + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) 1001)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) j dp_l)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) j old0)
  ** (intArray.undef_seg ( &( "old" ) ) j 1001)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) j qidx0)
  ** (intArray.undef_seg ( &( "q_idx" ) ) j 1001)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) j qval0)
  ** (intArray.undef_seg ( &( "q_val" ) ) j 1001)

noncomputable def multipleKnapsack_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) 1001)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) j old0)
  ** (intArray.undef_seg ( &( "old" ) ) j 1001)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) j qidx0)
  ** (intArray.undef_seg ( &( "q_idx" ) ) j 1001)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) j qval0)
  ** (intArray.undef_seg ( &( "q_val" ) ) j 1001)
|--
  “ (j <= capacity) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = j) ” &&
  “ (((@Zlength Int) (old0)) = j) ” &&
  “ (((@Zlength Int) (qidx0)) = j) ” &&
  “ (((@Zlength Int) (qval0)) = j) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "old" ) ) + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "old" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) 1001)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) j old0)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) j qidx0)
  ** (intArray.undef_seg ( &( "q_idx" ) ) j 1001)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) j qval0)
  ** (intArray.undef_seg ( &( "q_val" ) ) j 1001)

noncomputable def multipleKnapsack_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.seg ( &( "old" ) ) (0 : Int) (j + 1) (old0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "old" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) 1001)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) j qidx0)
  ** (intArray.undef_seg ( &( "q_idx" ) ) j 1001)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) j qval0)
  ** (intArray.undef_seg ( &( "q_val" ) ) j 1001)
|--
  “ (j <= capacity) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = j) ” &&
  “ (((@Zlength Int) (old0)) = j) ” &&
  “ (((@Zlength Int) (qidx0)) = j) ” &&
  “ (((@Zlength Int) (qval0)) = j) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "q_idx" ) ) + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) (j + 1) (old0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "old" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) 1001)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) j qidx0)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) j qval0)
  ** (intArray.undef_seg ( &( "q_val" ) ) j 1001)

noncomputable def multipleKnapsack_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old0 : (List Int)) (qidx0 : (List Int)) (qval0 : (List Int)) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = j)) (PreH10 : (((@Zlength Int) (old0)) = j)) (PreH11 : (((@Zlength Int) (qidx0)) = j)) (PreH12 : (((@Zlength Int) (qval0)) = j)) (PreH13 : ((0 : Int) <= j)) (PreH14 : (j <= (capacity + 1))) (PreH15 : ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.seg ( &( "q_idx" ) ) (0 : Int) (j + 1) (qidx0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "q_idx" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) (j + 1) (old0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "old" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) 1001)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) j qval0)
  ** (intArray.undef_seg ( &( "q_val" ) ) j 1001)
|--
  “ (j <= capacity) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = j) ” &&
  “ (((@Zlength Int) (old0)) = j) ” &&
  “ (((@Zlength Int) (qidx0)) = j) ” &&
  “ (((@Zlength Int) (qval0)) = j) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) dp_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "q_val" ) ) + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "q_val" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "q_idx" ) ) (0 : Int) (j + 1) (qidx0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "q_idx" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "old" ) ) (0 : Int) (j + 1) (old0 ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "old" ) ) (j + 1) 1001)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (j + 1) (dp_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (j + 1) 1001)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.seg ( &( "q_val" ) ) (0 : Int) j qval0)

noncomputable def multipleKnapsack_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (j <= capacity) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l) ” &&
  “ (MKCopyPrefixSemantics dp_l old_l j) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "dp" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth j dp_l (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) j (0 : Int) (capacity + 1) dp_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (j <= capacity) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l) ” &&
  “ (MKCopyPrefixSemantics dp_l old_l j) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "old" ) ) + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "old" ) ) j (0 : Int) (capacity + 1) old_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (j > capacity) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l) ” &&
  “ (MKCopyPrefixSemantics dp_l old_l j) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((weights + (i * sizeof(INT)))) # Int |-> ((Znth i weights_l (0 : Int))))
  ** (intArray.missing_i weights i (0 : Int) n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (j > capacity) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l) ” &&
  “ (MKCopyPrefixSemantics dp_l old_l j) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((values + (i * sizeof(INT)))) # Int |-> ((Znth i values_l (0 : Int))))
  ** (intArray.missing_i values i (0 : Int) n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j > capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= j)) (PreH16 : (j <= (capacity + 1))) (PreH17 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH18 : (MKCopyPrefixSemantics dp_l old_l j)) (PreH19 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH20 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH21 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH22 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH23 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH24 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (j > capacity) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l) ” &&
  “ (MKCopyPrefixSemantics dp_l old_l j) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((counts + (i * sizeof(INT)))) # Int |-> ((Znth i counts_l (0 : Int))))
  ** (intArray.missing_i counts i (0 : Int) n counts_l)
  ** (intArray.full values n values_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (pos <= capacity)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= (capacity + 1))) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= (capacity + w))) (PreH32 : ((0 : Int) <= head)) (PreH33 : (head <= tail)) (PreH34 : (tail <= k)) (PreH35 : (tail <= (capacity + 1))) (PreH36 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH39 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH40 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH41 : (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH46 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH47 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (pos <= capacity) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= (capacity + 1)) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= (capacity + w)) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= k) ” &&
  “ (tail <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity) ” &&
  “ (MKQueueResultSemantics old_l qidx_l qval_l head tail r w v cnt k capacity) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "old" ) ) + (pos * sizeof(INT)))) # Int |-> ((Znth pos old_l (0 : Int))))
  ** (intArray.missing_i ( &( "old" ) ) pos (0 : Int) (capacity + 1) old_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head < tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (head < tail) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= capacity) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= capacity) ” &&
  “ (current = ((Znth pos old_l (0 : Int)) - (k * v))) ” &&
  “ ((-1000000) <= current) ” &&
  “ (current <= 1000000) ” &&
  “ ((0 : Int) <= (current + (k * v))) ” &&
  “ ((current + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= k) ” &&
  “ (tail <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity) ” &&
  “ (MKQueueDropSemantics old_l qidx_l qval_l head tail r w v cnt k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - ((k - 1) * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "q_idx" ) ) + (head * sizeof(INT)))) # Int |-> ((Znth head qidx_l (0 : Int))))
  ** (intArray.missing_i ( &( "q_idx" ) ) head (0 : Int) (capacity + 1) qidx_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head < tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (head < tail) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= capacity) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= capacity) ” &&
  “ (current = ((Znth pos old_l (0 : Int)) - (k * v))) ” &&
  “ ((-1000000) <= current) ” &&
  “ (current <= 1000000) ” &&
  “ ((0 : Int) <= (current + (k * v))) ” &&
  “ ((current + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= k) ” &&
  “ (tail <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity) ” &&
  “ (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "q_val" ) ) + ((tail - 1) * sizeof(INT)))) # Int |-> ((Znth (tail - 1) qval_l (0 : Int))))
  ** (intArray.missing_i ( &( "q_val" ) ) (tail - 1) (0 : Int) (capacity + 1) qval_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (head >= tail) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= capacity) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= capacity) ” &&
  “ (current = ((Znth pos old_l (0 : Int)) - (k * v))) ” &&
  “ ((-1000000) <= current) ” &&
  “ (current <= 1000000) ” &&
  “ ((0 : Int) <= (current + (k * v))) ” &&
  “ ((current + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= k) ” &&
  “ (tail <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity) ” &&
  “ (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "q_idx" ) ) + (tail * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "q_idx" ) ) tail (0 : Int) (capacity + 1) qidx_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((Znth (tail - 1) qval_l (0 : Int)) > current) ” &&
  “ (head < tail) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= capacity) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= capacity) ” &&
  “ (current = ((Znth pos old_l (0 : Int)) - (k * v))) ” &&
  “ ((-1000000) <= current) ” &&
  “ (current <= 1000000) ” &&
  “ ((0 : Int) <= (current + (k * v))) ” &&
  “ ((current + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= k) ” &&
  “ (tail <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity) ” &&
  “ (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "q_idx" ) ) + (tail * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "q_idx" ) ) tail (0 : Int) (capacity + 1) qidx_l)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (head >= tail) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= capacity) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= capacity) ” &&
  “ (current = ((Znth pos old_l (0 : Int)) - (k * v))) ” &&
  “ ((-1000000) <= current) ” &&
  “ (current <= 1000000) ” &&
  “ ((0 : Int) <= (current + (k * v))) ” &&
  “ ((current + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= k) ” &&
  “ (tail <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity) ” &&
  “ (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "q_val" ) ) + (tail * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "q_val" ) ) tail (0 : Int) (capacity + 1) qval_l)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((Znth (tail - 1) qval_l (0 : Int)) > current) ” &&
  “ (head < tail) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= capacity) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= capacity) ” &&
  “ (current = ((Znth pos old_l (0 : Int)) - (k * v))) ” &&
  “ ((-1000000) <= current) ” &&
  “ (current <= 1000000) ” &&
  “ ((0 : Int) <= (current + (k * v))) ” &&
  “ ((current + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= k) ” &&
  “ (tail <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity) ” &&
  “ (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "q_val" ) ) + (tail * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "q_val" ) ) tail (0 : Int) (capacity + 1) qval_l)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (head >= tail) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= capacity) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= capacity) ” &&
  “ (current = ((Znth pos old_l (0 : Int)) - (k * v))) ” &&
  “ ((-1000000) <= current) ” &&
  “ (current <= 1000000) ” &&
  “ ((0 : Int) <= (current + (k * v))) ” &&
  “ ((current + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= k) ” &&
  “ (tail <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity) ” &&
  “ (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "q_val" ) ) + (head * sizeof(INT)))) # Int |-> ((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int))))
  ** (intArray.missing_i ( &( "q_val" ) ) head (0 : Int) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : (head >= tail)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i < n)) (PreH15 : ((0 : Int) <= r)) (PreH16 : (r < w)) (PreH17 : (r <= capacity)) (PreH18 : (w = (Znth i weights_l (0 : Int)))) (PreH19 : (v = (Znth i values_l (0 : Int)))) (PreH20 : (cnt = (Znth i counts_l (0 : Int)))) (PreH21 : (1 <= w)) (PreH22 : (w <= (capacity + 1))) (PreH23 : ((0 : Int) <= v)) (PreH24 : (v <= 1000)) (PreH25 : ((0 : Int) <= cnt)) (PreH26 : (cnt <= capacity)) (PreH27 : (pos = (r + (k * w)))) (PreH28 : ((0 : Int) <= k)) (PreH29 : (k <= capacity)) (PreH30 : ((0 : Int) <= pos)) (PreH31 : (pos <= capacity)) (PreH32 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH33 : ((-1000000) <= current)) (PreH34 : (current <= 1000000)) (PreH35 : ((0 : Int) <= (current + (k * v)))) (PreH36 : ((current + (k * v)) <= 1000000)) (PreH37 : ((0 : Int) <= head)) (PreH38 : (head <= tail)) (PreH39 : (tail <= k)) (PreH40 : (tail <= (capacity + 1))) (PreH41 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH42 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH43 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH44 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH45 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH46 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH50 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH51 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH52 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH53 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH54 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (head >= tail) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= capacity) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= capacity) ” &&
  “ (current = ((Znth pos old_l (0 : Int)) - (k * v))) ” &&
  “ ((-1000000) <= current) ” &&
  “ (current <= 1000000) ” &&
  “ ((0 : Int) <= (current + (k * v))) ” &&
  “ ((current + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= k) ” &&
  “ (tail <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity) ” &&
  “ (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "dp" ) ) + (pos * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "dp" ) ) pos (0 : Int) (capacity + 1) dp_l)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((Znth (tail - 1) qval_l (0 : Int)) > current) ” &&
  “ (head < tail) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= capacity) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= capacity) ” &&
  “ (current = ((Znth pos old_l (0 : Int)) - (k * v))) ” &&
  “ ((-1000000) <= current) ” &&
  “ (current <= 1000000) ” &&
  “ ((0 : Int) <= (current + (k * v))) ” &&
  “ ((current + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= k) ” &&
  “ (tail <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity) ” &&
  “ (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "q_val" ) ) + (head * sizeof(INT)))) # Int |-> ((Znth head ((@replace_Znth Int) (tail) (current) (qval_l)) (0 : Int))))
  ** (intArray.missing_i ( &( "q_val" ) ) head (0 : Int) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) (r : Int) (w : Int) (v : Int) (cnt : Int) (pos : Int) (k : Int) (current : Int) (head : Int) (tail : Int) ,
forall (PreH1 : ((Znth (tail - 1) qval_l (0 : Int)) > current)) (PreH2 : (head < tail)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 1000)) (PreH5 : ((0 : Int) <= capacity)) (PreH6 : (capacity <= 1000)) (PreH7 : (((@Zlength Int) (weights_l)) = n)) (PreH8 : (((@Zlength Int) (values_l)) = n)) (PreH9 : (((@Zlength Int) (counts_l)) = n)) (PreH10 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH13 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i < n)) (PreH16 : ((0 : Int) <= r)) (PreH17 : (r < w)) (PreH18 : (r <= capacity)) (PreH19 : (w = (Znth i weights_l (0 : Int)))) (PreH20 : (v = (Znth i values_l (0 : Int)))) (PreH21 : (cnt = (Znth i counts_l (0 : Int)))) (PreH22 : (1 <= w)) (PreH23 : (w <= (capacity + 1))) (PreH24 : ((0 : Int) <= v)) (PreH25 : (v <= 1000)) (PreH26 : ((0 : Int) <= cnt)) (PreH27 : (cnt <= capacity)) (PreH28 : (pos = (r + (k * w)))) (PreH29 : ((0 : Int) <= k)) (PreH30 : (k <= capacity)) (PreH31 : ((0 : Int) <= pos)) (PreH32 : (pos <= capacity)) (PreH33 : (current = ((Znth pos old_l (0 : Int)) - (k * v)))) (PreH34 : ((-1000000) <= current)) (PreH35 : (current <= 1000000)) (PreH36 : ((0 : Int) <= (current + (k * v)))) (PreH37 : ((current + (k * v)) <= 1000000)) (PreH38 : ((0 : Int) <= head)) (PreH39 : (head <= tail)) (PreH40 : (tail <= k)) (PreH41 : (tail <= (capacity + 1))) (PreH42 : (MKDPTableSemantics weights_l values_l counts_l i capacity old_l)) (PreH43 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l)) (PreH44 : ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l)) (PreH45 : forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000)))) (PreH46 : (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity)) (PreH47 : (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current)) (PreH48 : ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH49 : ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l)))) (PreH50 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH51 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH52 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH53 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH54 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH55 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ ((Znth (tail - 1) qval_l (0 : Int)) > current) ” &&
  “ (head < tail) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= r) ” &&
  “ (r < w) ” &&
  “ (r <= capacity) ” &&
  “ (w = (Znth i weights_l (0 : Int))) ” &&
  “ (v = (Znth i values_l (0 : Int))) ” &&
  “ (cnt = (Znth i counts_l (0 : Int))) ” &&
  “ (1 <= w) ” &&
  “ (w <= (capacity + 1)) ” &&
  “ ((0 : Int) <= v) ” &&
  “ (v <= 1000) ” &&
  “ ((0 : Int) <= cnt) ” &&
  “ (cnt <= capacity) ” &&
  “ (pos = (r + (k * w))) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= capacity) ” &&
  “ ((0 : Int) <= pos) ” &&
  “ (pos <= capacity) ” &&
  “ (current = ((Znth pos old_l (0 : Int)) - (k * v))) ” &&
  “ ((-1000000) <= current) ” &&
  “ (current <= 1000000) ” &&
  “ ((0 : Int) <= (current + (k * v))) ” &&
  “ ((current + (k * v)) <= 1000000) ” &&
  “ ((0 : Int) <= head) ” &&
  “ (head <= tail) ” &&
  “ (tail <= k) ” &&
  “ (tail <= (capacity + 1)) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity old_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) old_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000000)) old_l) ” &&
  “ forall (p : Int), forall (a : Int), (((((0 : Int) <= p) ∧ (p <= capacity)) ∧ (MKTransitionSemantics old_l w v cnt capacity p a)) -> (((0 : Int) <= a) ∧ (a <= 1000000))) ” &&
  “ (MKItemResiduePrefixSemantics old_l dp_l r w v cnt k capacity) ” &&
  “ (MKQueuePendingSemantics old_l qidx_l qval_l head tail r w v cnt k current) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-(k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((1000000 - (k * v)))) ((@sublist Int) (head) (tail) (qval_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "dp" ) ) + (pos * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "dp" ) ) pos (0 : Int) (capacity + 1) dp_l)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (current) (qval_l)))
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) ((@replace_Znth Int) (tail) (k) (qidx_l)))
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)

noncomputable def multipleKnapsack_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (weights_l : (List Int)) (values_l : (List Int)) (counts_l : (List Int)) (weights : Int) (values : Int) (counts : Int) (n : Int) (capacity : Int) (dp_l : (List Int)) (old_l : (List Int)) (qidx_l : (List Int)) (qval_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 1000)) (PreH4 : ((0 : Int) <= capacity)) (PreH5 : (capacity <= 1000)) (PreH6 : (((@Zlength Int) (weights_l)) = n)) (PreH7 : (((@Zlength Int) (values_l)) = n)) (PreH8 : (((@Zlength Int) (counts_l)) = n)) (PreH9 : (((@Zlength Int) (dp_l)) = (capacity + 1))) (PreH10 : (((@Zlength Int) (old_l)) = (capacity + 1))) (PreH11 : (((@Zlength Int) (qidx_l)) = (capacity + 1))) (PreH12 : (((@Zlength Int) (qval_l)) = (capacity + 1))) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l)) (PreH18 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l)) (PreH19 : ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l)) (PreH20 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l)) (PreH21 : ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l)) ,
  (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.full ( &( "dp" ) ) (capacity + 1) dp_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)
|--
  “ (i >= n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 1000) ” &&
  “ ((0 : Int) <= capacity) ” &&
  “ (capacity <= 1000) ” &&
  “ (((@Zlength Int) (weights_l)) = n) ” &&
  “ (((@Zlength Int) (values_l)) = n) ” &&
  “ (((@Zlength Int) (counts_l)) = n) ” &&
  “ (((@Zlength Int) (dp_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (old_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qidx_l)) = (capacity + 1)) ” &&
  “ (((@Zlength Int) (qval_l)) = (capacity + 1)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (MKDPTableSemantics weights_l values_l counts_l i capacity dp_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (1)) weights_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((capacity + 1))) weights_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) values_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (1000)) values_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) counts_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (capacity)) counts_l) ”
  &&  (((( &( "dp" ) ) + (capacity * sizeof(INT)))) # Int |-> ((Znth capacity dp_l (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) capacity (0 : Int) (capacity + 1) dp_l)
  ** (intArray.full weights n weights_l)
  ** (intArray.full values n values_l)
  ** (intArray.full counts n counts_l)
  ** (intArray.undef_seg ( &( "dp" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "old" ) ) (capacity + 1) old_l)
  ** (intArray.undef_seg ( &( "old" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_idx" ) ) (capacity + 1) qidx_l)
  ** (intArray.undef_seg ( &( "q_idx" ) ) (capacity + 1) 1001)
  ** (intArray.full ( &( "q_val" ) ) (capacity + 1) qval_l)
  ** (intArray.undef_seg ( &( "q_val" ) ) (capacity + 1) 1001)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_multipleKnapsack_safety_wit_1 : multipleKnapsack_safety_wit_1 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_2 : multipleKnapsack_safety_wit_2 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_3 : multipleKnapsack_safety_wit_3 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_4 : multipleKnapsack_safety_wit_4 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_5 : multipleKnapsack_safety_wit_5 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_6 : multipleKnapsack_safety_wit_6 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_7 : multipleKnapsack_safety_wit_7 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_8 : multipleKnapsack_safety_wit_8 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_9 : multipleKnapsack_safety_wit_9 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_10 : multipleKnapsack_safety_wit_10 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_11 : multipleKnapsack_safety_wit_11 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_12 : multipleKnapsack_safety_wit_12 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_13 : multipleKnapsack_safety_wit_13 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_14 : multipleKnapsack_safety_wit_14 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_15 : multipleKnapsack_safety_wit_15 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_16 : multipleKnapsack_safety_wit_16 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_18 : multipleKnapsack_safety_wit_18 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_19 : multipleKnapsack_safety_wit_19 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_20 : multipleKnapsack_safety_wit_20 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_21 : multipleKnapsack_safety_wit_21 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_22 : multipleKnapsack_safety_wit_22 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_23 : multipleKnapsack_safety_wit_23 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_24 : multipleKnapsack_safety_wit_24 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_25 : multipleKnapsack_safety_wit_25 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_26 : multipleKnapsack_safety_wit_26 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_27 : multipleKnapsack_safety_wit_27 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_28 : multipleKnapsack_safety_wit_28 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_29 : multipleKnapsack_safety_wit_29 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_31 : multipleKnapsack_safety_wit_31 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_33 : multipleKnapsack_safety_wit_33 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_34 : multipleKnapsack_safety_wit_34 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_35 : multipleKnapsack_safety_wit_35 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_36 : multipleKnapsack_safety_wit_36 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_37 : multipleKnapsack_safety_wit_37 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_38 : multipleKnapsack_safety_wit_38 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_39 : multipleKnapsack_safety_wit_39 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_40 : multipleKnapsack_safety_wit_40 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_41 : multipleKnapsack_safety_wit_41 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_42 : multipleKnapsack_safety_wit_42 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_43 : multipleKnapsack_safety_wit_43 (programVariables := programVariables)
  proof_of_multipleKnapsack_return_wit_1 : multipleKnapsack_return_wit_1 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_1 : multipleKnapsack_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_2 : multipleKnapsack_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_3 : multipleKnapsack_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_4 : multipleKnapsack_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_5 : multipleKnapsack_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_6 : multipleKnapsack_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_7 : multipleKnapsack_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_8 : multipleKnapsack_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_9 : multipleKnapsack_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_10 : multipleKnapsack_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_11 : multipleKnapsack_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_12 : multipleKnapsack_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_13 : multipleKnapsack_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_14 : multipleKnapsack_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_15 : multipleKnapsack_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_16 : multipleKnapsack_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_17 : multipleKnapsack_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_18 : multipleKnapsack_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_19 : multipleKnapsack_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_20 : multipleKnapsack_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_multipleKnapsack_partial_solve_wit_21 : multipleKnapsack_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_17 : multipleKnapsack_safety_wit_17 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_30 : multipleKnapsack_safety_wit_30 (programVariables := programVariables)
  proof_of_multipleKnapsack_safety_wit_32 : multipleKnapsack_safety_wit_32 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_1 : multipleKnapsack_entail_wit_1 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_2 : multipleKnapsack_entail_wit_2 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_3 : multipleKnapsack_entail_wit_3 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_4 : multipleKnapsack_entail_wit_4 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_5 : multipleKnapsack_entail_wit_5 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_6 : multipleKnapsack_entail_wit_6 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_7 : multipleKnapsack_entail_wit_7 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_8 : multipleKnapsack_entail_wit_8 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_9 : multipleKnapsack_entail_wit_9 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_10_1 : multipleKnapsack_entail_wit_10_1 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_10_2 : multipleKnapsack_entail_wit_10_2 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_11 : multipleKnapsack_entail_wit_11 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_12_1 : multipleKnapsack_entail_wit_12_1 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_12_2 : multipleKnapsack_entail_wit_12_2 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_13 : multipleKnapsack_entail_wit_13 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_14 : multipleKnapsack_entail_wit_14 (programVariables := programVariables)
  proof_of_multipleKnapsack_entail_wit_15 : multipleKnapsack_entail_wit_15 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.multiple_knapsack.multiple_knapsack_goal
