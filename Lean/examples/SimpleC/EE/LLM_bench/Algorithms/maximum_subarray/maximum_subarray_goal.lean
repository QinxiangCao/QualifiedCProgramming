import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program
import SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program
open SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance maximum_subarray_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def max_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) ,
forall (PreH1 : (a > b)) ,
  TT && emp 
|--
  “ (a = (max_Z (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) ,
forall (PreH1 : (a > b)) ,
  TT && emp 
|--
  “ (a = (max_Z (a) (b))) ”
  &&  emp
)

noncomputable def max_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a > b)) ,
  (a = (max_Z (a) (b)))

noncomputable def max_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (a : Int) (b : Int) ,
forall (PreH1 : (a <= b)) ,
  TT && emp 
|--
  “ (b = (max_Z (a) (b))) ”
  &&  emp
) ∨
(
forall (a : Int) (b : Int) ,
forall (PreH1 : (a <= b)) ,
  TT && emp 
|--
  “ (b = (max_Z (a) (b))) ”
  &&  emp
)

noncomputable def max_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (a : Int) (b : Int) ,
forall (PreH1 : (a <= b)) ,
  (b = (max_Z (a) (b)))

noncomputable def max_sub_array_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (l)) = n)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_sub_array_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n = (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ False ”

noncomputable def max_sub_array_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_sub_array_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "res" ) )) # Int |->_)
  ** (intArray.full arr n l)
  ** ((( &( "cur" ) )) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def max_sub_array_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full arr n l)
  ** ((( &( "res" ) )) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** ((( &( "cur" ) )) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_sub_array_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) (cur : Int) (res : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur)) (PreH12 : (MaxSubarraySumPrefix l i res)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full arr n l)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((cur + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cur + (Znth i l (0 : Int)))) ”
) ∨
(
forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) (cur : Int) (res : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur)) (PreH12 : (MaxSubarraySumPrefix l i res)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full arr n l)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((cur + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cur + (Znth i l (0 : Int)))) ”
)

noncomputable def max_sub_array_safety_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) (cur : Int) (res : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur)) (PreH12 : (MaxSubarraySumPrefix l i res)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full arr n l)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((cur + (Znth i l (0 : Int))) <= INT_MAX) ”

noncomputable def max_sub_array_safety_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) (cur : Int) (res : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur)) (PreH12 : (MaxSubarraySumPrefix l i res)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full arr n l)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cur" ) )) # Int |-> (cur))
  ** ((( &( "res" ) )) # Int |-> (res))
|--
  “ ((INT_MIN) <= (cur + (Znth i l (0 : Int)))) ”

noncomputable def max_sub_array_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) (cur : Int) (res : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l (0 : Int))) ((cur + (Znth i l (0 : Int))))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur)) (PreH14 : (MaxSubarraySumPrefix l i res)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full arr n l)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cur" ) )) # Int |-> (retval))
  ** ((( &( "res" ) )) # Int |-> (retval_2))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def max_sub_array_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) (cur : Int) (res : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l (0 : Int))) ((cur + (Znth i l (0 : Int))))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur)) (PreH14 : (MaxSubarraySumPrefix l i res)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full arr n l)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cur" ) )) # Int |-> (retval))
  ** ((( &( "res" ) )) # Int |-> (retval_2))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def max_sub_array_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full arr n l)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ ((-10000) <= (Znth (0 : Int) l (0 : Int))) ” &&
  “ ((Znth (0 : Int) l (0 : Int)) <= 1000000000) ” &&
  “ ((-10000) <= (Znth (0 : Int) l (0 : Int))) ” &&
  “ ((Znth (0 : Int) l (0 : Int)) <= 1000000000) ” &&
  “ (MaxSuffixSumPrefix l 1 (Znth (0 : Int) l (0 : Int))) ” &&
  “ (MaxSubarraySumPrefix l 1 (Znth (0 : Int) l (0 : Int))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full arr n l)
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (MaxSubarraySumPrefix l 1 (Znth (0 : Int) l (0 : Int))) ” &&
  “ (MaxSuffixSumPrefix l 1 (Znth (0 : Int) l (0 : Int))) ” &&
  “ ((Znth (0 : Int) l (0 : Int)) <= 1000000000) ” &&
  “ ((-10000) <= (Znth (0 : Int) l (0 : Int))) ” &&
  “ ((Znth (0 : Int) l (0 : Int)) <= 1000000000) ” &&
  “ ((-10000) <= (Znth (0 : Int) l (0 : Int))) ”
  &&  emp
)

noncomputable def max_sub_array_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (MaxSubarraySumPrefix l 1 (Znth (0 : Int) l (0 : Int)))

noncomputable def max_sub_array_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (MaxSuffixSumPrefix l 1 (Znth (0 : Int) l (0 : Int)))

noncomputable def max_sub_array_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((Znth (0 : Int) l (0 : Int)) <= 1000000000)

noncomputable def max_sub_array_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((-10000) <= (Znth (0 : Int) l (0 : Int)))

noncomputable def max_sub_array_entail_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((Znth (0 : Int) l (0 : Int)) <= 1000000000)

noncomputable def max_sub_array_entail_wit_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((-10000) <= (Znth (0 : Int) l (0 : Int)))

noncomputable def max_sub_array_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) (cur : Int) (res : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l (0 : Int))) ((cur + (Znth i l (0 : Int))))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur)) (PreH14 : (MaxSubarraySumPrefix l i res)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full arr n l)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((-10000) <= retval) ” &&
  “ (retval <= 1000000000) ” &&
  “ ((-10000) <= retval_2) ” &&
  “ (retval_2 <= 1000000000) ” &&
  “ (MaxSuffixSumPrefix l (i + 1) retval) ” &&
  “ (MaxSubarraySumPrefix l (i + 1) retval_2) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full arr n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (cur : Int) (res : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l (0 : Int))) ((cur + (Znth i l (0 : Int))))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur)) (PreH14 : (MaxSubarraySumPrefix l i res)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (MaxSubarraySumPrefix l (i + 1) retval_2) ” &&
  “ (MaxSuffixSumPrefix l (i + 1) retval) ” &&
  “ (retval_2 <= 1000000000) ” &&
  “ ((-10000) <= retval_2) ” &&
  “ (retval <= 1000000000) ” &&
  “ ((-10000) <= retval) ”
  &&  emp
)

noncomputable def max_sub_array_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (cur : Int) (res : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l (0 : Int))) ((cur + (Znth i l (0 : Int))))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur)) (PreH14 : (MaxSubarraySumPrefix l i res)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (MaxSubarraySumPrefix l (i + 1) retval_2)

noncomputable def max_sub_array_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (cur : Int) (res : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l (0 : Int))) ((cur + (Znth i l (0 : Int))))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur)) (PreH14 : (MaxSubarraySumPrefix l i res)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (MaxSuffixSumPrefix l (i + 1) retval)

noncomputable def max_sub_array_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (cur : Int) (res : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l (0 : Int))) ((cur + (Znth i l (0 : Int))))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur)) (PreH14 : (MaxSubarraySumPrefix l i res)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (retval_2 <= 1000000000)

noncomputable def max_sub_array_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (cur : Int) (res : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l (0 : Int))) ((cur + (Znth i l (0 : Int))))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur)) (PreH14 : (MaxSubarraySumPrefix l i res)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((-10000) <= retval_2)

noncomputable def max_sub_array_entail_wit_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (cur : Int) (res : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l (0 : Int))) ((cur + (Znth i l (0 : Int))))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur)) (PreH14 : (MaxSubarraySumPrefix l i res)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (retval <= 1000000000)

noncomputable def max_sub_array_entail_wit_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (cur : Int) (res : Int) (retval : Int) (retval_2 : Int) ,
forall (PreH1 : (retval_2 = (max_Z (res) (retval)))) (PreH2 : (retval = (max_Z ((Znth i l (0 : Int))) ((cur + (Znth i l (0 : Int))))))) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : (1 <= i)) (PreH8 : (i <= n)) (PreH9 : ((-10000) <= cur)) (PreH10 : (cur <= 1000000000)) (PreH11 : ((-10000) <= res)) (PreH12 : (res <= 1000000000)) (PreH13 : (MaxSuffixSumPrefix l i cur)) (PreH14 : (MaxSubarraySumPrefix l i res)) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((-10000) <= retval)

noncomputable def max_sub_array_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) (cur : Int) (res : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur)) (PreH12 : (MaxSubarraySumPrefix l i res)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full arr n l)
|--
  “ (MaxSubarraySumPrefix l n res) ”
  &&  (intArray.full arr n l)
) ∨
(
forall (l : (List Int)) (n : Int) (i : Int) (cur : Int) (res : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur)) (PreH12 : (MaxSubarraySumPrefix l i res)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (MaxSubarraySumPrefix l n res) ”
  &&  emp
)

noncomputable def max_sub_array_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (i : Int) (cur : Int) (res : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur)) (PreH12 : (MaxSubarraySumPrefix l i res)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (MaxSubarraySumPrefix l n res)

noncomputable def max_sub_array_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full arr n l)
|--
  “ (n ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((arr + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** (intArray.missing_i arr (0 : Int) (0 : Int) n l)

noncomputable def max_sub_array_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n ≠ (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH6 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full arr n l)
|--
  “ (n ≠ (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((arr + ((0 : Int) * sizeof(INT)))) # Int |-> ((Znth (0 : Int) l (0 : Int))))
  ** (intArray.missing_i arr (0 : Int) (0 : Int) n l)

noncomputable def max_sub_array_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) (cur : Int) (res : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur)) (PreH12 : (MaxSubarraySumPrefix l i res)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full arr n l)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((-10000) <= cur) ” &&
  “ (cur <= 1000000000) ” &&
  “ ((-10000) <= res) ” &&
  “ (res <= 1000000000) ” &&
  “ (MaxSuffixSumPrefix l i cur) ” &&
  “ (MaxSubarraySumPrefix l i res) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) n l)

noncomputable def max_sub_array_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) (cur : Int) (res : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur)) (PreH12 : (MaxSubarraySumPrefix l i res)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full arr n l)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((-10000) <= cur) ” &&
  “ (cur <= 1000000000) ” &&
  “ ((-10000) <= res) ” &&
  “ (res <= 1000000000) ” &&
  “ (MaxSuffixSumPrefix l i cur) ” &&
  “ (MaxSubarraySumPrefix l i res) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) n l)

noncomputable def max_sub_array_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) (cur : Int) (res : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (l)) = n)) (PreH5 : (1 <= i)) (PreH6 : (i <= n)) (PreH7 : ((-10000) <= cur)) (PreH8 : (cur <= 1000000000)) (PreH9 : ((-10000) <= res)) (PreH10 : (res <= 1000000000)) (PreH11 : (MaxSuffixSumPrefix l i cur)) (PreH12 : (MaxSubarraySumPrefix l i res)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full arr n l)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((-10000) <= cur) ” &&
  “ (cur <= 1000000000) ” &&
  “ ((-10000) <= res) ” &&
  “ (res <= 1000000000) ” &&
  “ (MaxSuffixSumPrefix l i cur) ” &&
  “ (MaxSubarraySumPrefix l i res) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full arr n l)

noncomputable def max_sub_array_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (i : Int) (cur : Int) (res : Int) (retval : Int) ,
forall (PreH1 : (retval = (max_Z ((Znth i l (0 : Int))) ((cur + (Znth i l (0 : Int))))))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : (1 <= i)) (PreH7 : (i <= n)) (PreH8 : ((-10000) <= cur)) (PreH9 : (cur <= 1000000000)) (PreH10 : ((-10000) <= res)) (PreH11 : (res <= 1000000000)) (PreH12 : (MaxSuffixSumPrefix l i cur)) (PreH13 : (MaxSubarraySumPrefix l i res)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.full arr n l)
|--
  “ (retval = (max_Z ((Znth i l (0 : Int))) ((cur + (Znth i l (0 : Int)))))) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ (1 <= i) ” &&
  “ (i <= n) ” &&
  “ ((-10000) <= cur) ” &&
  “ (cur <= 1000000000) ” &&
  “ ((-10000) <= res) ” &&
  “ (res <= 1000000000) ” &&
  “ (MaxSuffixSumPrefix l i cur) ” &&
  “ (MaxSubarraySumPrefix l i res) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full arr n l)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_max_sub_array_safety_wit_1 : max_sub_array_safety_wit_1 (programVariables := programVariables)
  proof_of_max_sub_array_safety_wit_2 : max_sub_array_safety_wit_2 (programVariables := programVariables)
  proof_of_max_sub_array_safety_wit_3 : max_sub_array_safety_wit_3 (programVariables := programVariables)
  proof_of_max_sub_array_safety_wit_4 : max_sub_array_safety_wit_4 (programVariables := programVariables)
  proof_of_max_sub_array_safety_wit_5 : max_sub_array_safety_wit_5 (programVariables := programVariables)
  proof_of_max_sub_array_safety_wit_7 : max_sub_array_safety_wit_7 (programVariables := programVariables)
  proof_of_max_sub_array_safety_wit_8 : max_sub_array_safety_wit_8 (programVariables := programVariables)
  proof_of_max_sub_array_partial_solve_wit_1 : max_sub_array_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_max_sub_array_partial_solve_wit_2 : max_sub_array_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_max_sub_array_partial_solve_wit_3 : max_sub_array_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_max_sub_array_partial_solve_wit_4 : max_sub_array_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_max_sub_array_partial_solve_wit_5 : max_sub_array_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_max_sub_array_partial_solve_wit_6 : max_sub_array_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_max_return_wit_1 : max_return_wit_1 (programVariables := programVariables)
  proof_of_max_return_wit_2 : max_return_wit_2 (programVariables := programVariables)
  proof_of_max_sub_array_safety_wit_6 : max_sub_array_safety_wit_6 (programVariables := programVariables)
  proof_of_max_sub_array_entail_wit_1 : max_sub_array_entail_wit_1 (programVariables := programVariables)
  proof_of_max_sub_array_entail_wit_2 : max_sub_array_entail_wit_2 (programVariables := programVariables)
  proof_of_max_sub_array_return_wit_1 : max_sub_array_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.maximum_subarray.maximum_subarray_goal
