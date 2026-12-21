import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program
import SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program
open SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance split_array_largest_sum_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def check_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : ((0 : Int) <= cap)) (PreH6 : (cap <= 1000000000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH9 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) ,
  ((( &( "cnt" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cap" ) )) # Int |-> (cap))
  ** (intArray.full arr n l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : ((0 : Int) <= cap)) (PreH6 : (cap <= 1000000000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH9 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) ,
  ((( &( "cur" ) )) # Int |->_)
  ** ((( &( "cnt" ) )) # Int |-> (1))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cap" ) )) # Int |-> (cap))
  ** (intArray.full arr n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : ((0 : Int) <= cap)) (PreH6 : (cap <= 1000000000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH9 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "cur" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "cnt" ) )) # Int |-> (1))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cap" ) )) # Int |-> (cap))
  ** (intArray.full arr n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) > cap)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : ((0 : Int) <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Int) (l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1))) (PreH16 : ((0 : Int) <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (intArray.full arr n l)
  ** ((( &( "x" ) )) # Int |-> ((Znth i l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cap" ) )) # Int |-> (cap))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "cur" ) )) # Int |-> (cur))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) <= cap)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : ((0 : Int) <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Int) (l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1))) (PreH16 : ((0 : Int) <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (intArray.full arr n l)
  ** ((( &( "x" ) )) # Int |-> ((Znth i l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cap" ) )) # Int |-> (cap))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "cur" ) )) # Int |-> (cur))
|--
  “ ((cur + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cur + (Znth i l (0 : Int)))) ”

noncomputable def check_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i l (0 : Int))) > cap)) (PreH2 : ((Znth i l (0 : Int)) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : ((0 : Int) <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (intArray.full arr n l)
  ** ((( &( "x" ) )) # Int |-> ((Znth i l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cap" ) )) # Int |-> (cap))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "cur" ) )) # Int |-> (cur))
|--
  “ ((cnt + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cnt + 1)) ”

noncomputable def check_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i l (0 : Int))) > cap)) (PreH2 : ((Znth i l (0 : Int)) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : ((0 : Int) <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (intArray.full arr n l)
  ** ((( &( "x" ) )) # Int |-> ((Znth i l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cap" ) )) # Int |-> (cap))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "cur" ) )) # Int |-> (cur))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i l (0 : Int))) <= cap)) (PreH2 : ((Znth i l (0 : Int)) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : ((0 : Int) <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (intArray.full arr n l)
  ** ((( &( "x" ) )) # Int |-> ((Znth i l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cap" ) )) # Int |-> (cap))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "cur" ) )) # Int |-> (cur))
|--
  “ ((cur + (Znth i l (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cur + (Znth i l (0 : Int)))) ”

noncomputable def check_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i l (0 : Int))) > cap)) (PreH2 : ((Znth i l (0 : Int)) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : ((0 : Int) <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (intArray.full arr n l)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cap" ) )) # Int |-> (cap))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> ((cnt + 1)))
  ** ((( &( "cur" ) )) # Int |-> ((Znth i l (0 : Int))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def check_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i l (0 : Int))) > cap)) (PreH2 : ((Znth i l (0 : Int)) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : ((0 : Int) <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (intArray.full arr n l)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cap" ) )) # Int |-> (cap))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> ((cnt + 1)))
  ** ((( &( "cur" ) )) # Int |-> ((Znth i l (0 : Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i l (0 : Int))) <= cap)) (PreH2 : ((Znth i l (0 : Int)) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : ((0 : Int) <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (intArray.full arr n l)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cap" ) )) # Int |-> (cap))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "cur" ) )) # Int |-> ((cur + (Znth i l (0 : Int)))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def check_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i l (0 : Int))) <= cap)) (PreH2 : ((Znth i l (0 : Int)) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : ((0 : Int) <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (intArray.full arr n l)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cap" ) )) # Int |-> (cap))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "cur" ) )) # Int |-> ((cur + (Znth i l (0 : Int)))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : (cnt <= m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : ((0 : Int) <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Int) (l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1))) (PreH16 : ((0 : Int) <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cap" ) )) # Int |-> (cap))
  ** (intArray.full arr n l)
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "cur" ) )) # Int |-> (cur))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def check_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : (cnt > m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : ((0 : Int) <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Int) (l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1))) (PreH16 : ((0 : Int) <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "cap" ) )) # Int |-> (cap))
  ** (intArray.full arr n l)
  ** ((( &( "cnt" ) )) # Int |-> (cnt))
  ** ((( &( "cur" ) )) # Int |-> (cur))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def check_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : ((0 : Int) <= cap)) (PreH6 : (cap <= 1000000000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH9 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) ,
  (intArray.full arr n l)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ ((0 : Int) <= cap) ” &&
  “ (cap <= 1000000000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= ((0 : Int) + 1)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= cap) ” &&
  “ (SplitProgress ((@sublist Int) ((0 : Int)) ((0 : Int)) (l)) cap 1 (0 : Int)) ”
  &&  (intArray.full arr n l)
) ∨
(
forall (l : (List Int)) (n : Int) (m : Int) (cap : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : ((0 : Int) <= cap)) (PreH6 : (cap <= 1000000000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH9 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) ,
  TT && emp 
|--
  “ (SplitProgress ((@sublist Int) ((0 : Int)) ((0 : Int)) (l)) cap 1 (0 : Int)) ”
  &&  emp
)

noncomputable def check_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (m : Int) (cap : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : ((0 : Int) <= cap)) (PreH6 : (cap <= 1000000000)) (PreH7 : (((@Zlength Int) (l)) = n)) (PreH8 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH9 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) ,
  (SplitProgress ((@sublist Int) ((0 : Int)) ((0 : Int)) (l)) cap 1 (0 : Int))

noncomputable def check_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i l (0 : Int))) > cap)) (PreH2 : ((Znth i l (0 : Int)) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : ((0 : Int) <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (intArray.full arr n l)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ ((0 : Int) <= cap) ” &&
  “ (cap <= 1000000000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (1 <= (cnt + 1)) ” &&
  “ ((cnt + 1) <= ((i + 1) + 1)) ” &&
  “ ((0 : Int) <= (Znth i l (0 : Int))) ” &&
  “ ((Znth i l (0 : Int)) <= cap) ” &&
  “ (SplitProgress ((@sublist Int) ((0 : Int)) ((i + 1)) (l)) cap (cnt + 1) (Znth i l (0 : Int))) ”
  &&  (intArray.full arr n l)
) ∨
(
forall (l : (List Int)) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i l (0 : Int))) > cap)) (PreH2 : ((Znth i l (0 : Int)) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : ((0 : Int) <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  TT && emp 
|--
  “ (SplitProgress ((@sublist Int) ((0 : Int)) ((i + 1)) (l)) cap (cnt + 1) (Znth i l (0 : Int))) ”
  &&  emp
)

noncomputable def check_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i l (0 : Int))) > cap)) (PreH2 : ((Znth i l (0 : Int)) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : ((0 : Int) <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (SplitProgress ((@sublist Int) ((0 : Int)) ((i + 1)) (l)) cap (cnt + 1) (Znth i l (0 : Int)))

noncomputable def check_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i l (0 : Int))) <= cap)) (PreH2 : ((Znth i l (0 : Int)) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : ((0 : Int) <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (intArray.full arr n l)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ ((0 : Int) <= cap) ” &&
  “ (cap <= 1000000000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ (1 <= cnt) ” &&
  “ (cnt <= ((i + 1) + 1)) ” &&
  “ ((0 : Int) <= (cur + (Znth i l (0 : Int)))) ” &&
  “ ((cur + (Znth i l (0 : Int))) <= cap) ” &&
  “ (SplitProgress ((@sublist Int) ((0 : Int)) ((i + 1)) (l)) cap cnt (cur + (Znth i l (0 : Int)))) ”
  &&  (intArray.full arr n l)
) ∨
(
forall (l : (List Int)) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i l (0 : Int))) <= cap)) (PreH2 : ((Znth i l (0 : Int)) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : ((0 : Int) <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  TT && emp 
|--
  “ (SplitProgress ((@sublist Int) ((0 : Int)) ((i + 1)) (l)) cap cnt (cur + (Znth i l (0 : Int)))) ” &&
  “ ((0 : Int) <= (cur + (Znth i l (0 : Int)))) ”
  &&  emp
)

noncomputable def check_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i l (0 : Int))) <= cap)) (PreH2 : ((Znth i l (0 : Int)) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : ((0 : Int) <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (SplitProgress ((@sublist Int) ((0 : Int)) ((i + 1)) (l)) cap cnt (cur + (Znth i l (0 : Int))))

noncomputable def check_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((cur + (Znth i l (0 : Int))) <= cap)) (PreH2 : ((Znth i l (0 : Int)) <= cap)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (1 <= m)) (PreH7 : (m <= n)) (PreH8 : ((0 : Int) <= cap)) (PreH9 : (cap <= 1000000000)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= i)) (PreH14 : (i <= n)) (PreH15 : (1 <= cnt)) (PreH16 : (cnt <= (i + 1))) (PreH17 : ((0 : Int) <= cur)) (PreH18 : (cur <= cap)) (PreH19 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  ((0 : Int) <= (cur + (Znth i l (0 : Int))))

noncomputable def check_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : (cnt > m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : ((0 : Int) <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Int) (l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1))) (PreH16 : ((0 : Int) <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (intArray.full arr n l)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((0 : Int) = 1) -> (SplitFeasible l m cap)) ” &&
  “ (((0 : Int) = (0 : Int)) -> (SplitInfeasible l m cap)) ”
  &&  (intArray.full arr n l)
) ∨
(
forall (l : (List Int)) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : (cnt > m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : ((0 : Int) <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Int) (l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1))) (PreH16 : ((0 : Int) <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  TT && emp 
|--
  “ (((0 : Int) = (0 : Int)) -> (SplitInfeasible l m cap)) ”
  &&  emp
)

noncomputable def check_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : (cnt > m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : ((0 : Int) <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Int) (l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1))) (PreH16 : ((0 : Int) <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (((0 : Int) = (0 : Int)) -> (SplitInfeasible l m cap))

noncomputable def check_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : (cnt <= m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : ((0 : Int) <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Int) (l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1))) (PreH16 : ((0 : Int) <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (intArray.full arr n l)
|--
  “ ((0 : Int) <= 1) ” &&
  “ (1 <= 1) ” &&
  “ ((1 = 1) -> (SplitFeasible l m cap)) ” &&
  “ ((1 = (0 : Int)) -> (SplitInfeasible l m cap)) ”
  &&  (intArray.full arr n l)
) ∨
(
forall (l : (List Int)) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : (cnt <= m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : ((0 : Int) <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Int) (l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1))) (PreH16 : ((0 : Int) <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  TT && emp 
|--
  “ ((1 = 1) -> (SplitFeasible l m cap)) ”
  &&  emp
)

noncomputable def check_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : (cnt <= m)) (PreH2 : (i >= n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : ((0 : Int) <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Int) (l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1))) (PreH16 : ((0 : Int) <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  ((1 = 1) -> (SplitFeasible l m cap))

noncomputable def check_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) > cap)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : ((0 : Int) <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Int) (l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1))) (PreH16 : ((0 : Int) <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (intArray.full arr n l)
|--
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1) ” &&
  “ (((0 : Int) = 1) -> (SplitFeasible l m cap)) ” &&
  “ (((0 : Int) = (0 : Int)) -> (SplitInfeasible l m cap)) ”
  &&  (intArray.full arr n l)
) ∨
(
forall (l : (List Int)) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) > cap)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : ((0 : Int) <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Int) (l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1))) (PreH16 : ((0 : Int) <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  TT && emp 
|--
  “ (((0 : Int) = (0 : Int)) -> (SplitInfeasible l m cap)) ”
  &&  emp
)

noncomputable def check_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) > cap)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (1 <= m)) (PreH6 : (m <= n)) (PreH7 : ((0 : Int) <= cap)) (PreH8 : (cap <= 1000000000)) (PreH9 : (((@Zlength Int) (l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH11 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH12 : ((0 : Int) <= i)) (PreH13 : (i <= n)) (PreH14 : (1 <= cnt)) (PreH15 : (cnt <= (i + 1))) (PreH16 : ((0 : Int) <= cur)) (PreH17 : (cur <= cap)) (PreH18 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (((0 : Int) = (0 : Int)) -> (SplitInfeasible l m cap))

noncomputable def check_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (cap : Int) (i : Int) (cnt : Int) (cur : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : ((0 : Int) <= cap)) (PreH7 : (cap <= 1000000000)) (PreH8 : (((@Zlength Int) (l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH10 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH11 : ((0 : Int) <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= cnt)) (PreH14 : (cnt <= (i + 1))) (PreH15 : ((0 : Int) <= cur)) (PreH16 : (cur <= cap)) (PreH17 : (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur)) ,
  (intArray.full arr n l)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ ((0 : Int) <= cap) ” &&
  “ (cap <= 1000000000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ (1 <= cnt) ” &&
  “ (cnt <= (i + 1)) ” &&
  “ ((0 : Int) <= cur) ” &&
  “ (cur <= cap) ” &&
  “ (SplitProgress ((@sublist Int) ((0 : Int)) (i) (l)) cap cnt cur) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) n l)

noncomputable def splitArrayLargestSum_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (ans : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH7 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH8 : ((sum (l)) <= 1000000000)) (PreH9 : (MinimizedMaxSegmentSum l m ans)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= 1000000000)) ,
  ((( &( "left" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full arr n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def splitArrayLargestSum_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (ans : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH7 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH8 : ((sum (l)) <= 1000000000)) (PreH9 : (MinimizedMaxSegmentSum l m ans)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= 1000000000)) ,
  ((( &( "right" ) )) # Int |->_)
  ** ((( &( "left" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full arr n l)
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def splitArrayLargestSum_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH8 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full arr n l)
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((left + (Z.quot (right - left) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + (Z.quot (right - left) 2))) ”
) ∨
(
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH8 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full arr n l)
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((left + (Z.quot (right - left) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + (Z.quot (right - left) 2))) ”
)

noncomputable def splitArrayLargestSum_safety_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH8 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full arr n l)
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((left + (Z.quot (right - left) 2)) <= INT_MAX) ”

noncomputable def splitArrayLargestSum_safety_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH8 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full arr n l)
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((INT_MIN) <= (left + (Z.quot (right - left) 2))) ”

noncomputable def splitArrayLargestSum_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH8 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full arr n l)
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (((right - left) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def splitArrayLargestSum_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH8 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full arr n l)
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((right - left) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right - left)) ”

noncomputable def splitArrayLargestSum_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH8 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full arr n l)
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def splitArrayLargestSum_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + (Z.quot (right - left) 2))))) (PreH4 : ((retval = (0 : Int)) -> (SplitInfeasible l m (left + (Z.quot (right - left) 2))))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res)) (PreH19 : (retval = (0 : Int))) ,
  (intArray.full arr n l)
  ** ((( &( "ok" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (((left + (Z.quot (right - left) 2)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left + (Z.quot (right - left) 2)) + 1)) ”
) ∨
(
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + (Z.quot (right - left) 2))))) (PreH4 : ((retval = (0 : Int)) -> (SplitInfeasible l m (left + (Z.quot (right - left) 2))))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res)) (PreH19 : (retval = (0 : Int))) ,
  (intArray.full arr n l)
  ** ((( &( "ok" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (((left + (Z.quot (right - left) 2)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((left + (Z.quot (right - left) 2)) + 1)) ”
)

noncomputable def splitArrayLargestSum_safety_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + (Z.quot (right - left) 2))))) (PreH4 : ((retval = (0 : Int)) -> (SplitInfeasible l m (left + (Z.quot (right - left) 2))))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res)) (PreH19 : (retval = (0 : Int))) ,
  (intArray.full arr n l)
  ** ((( &( "ok" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (((left + (Z.quot (right - left) 2)) + 1) <= INT_MAX) ”

noncomputable def splitArrayLargestSum_safety_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + (Z.quot (right - left) 2))))) (PreH4 : ((retval = (0 : Int)) -> (SplitInfeasible l m (left + (Z.quot (right - left) 2))))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res)) (PreH19 : (retval = (0 : Int))) ,
  (intArray.full arr n l)
  ** ((( &( "ok" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((INT_MIN) <= ((left + (Z.quot (right - left) 2)) + 1)) ”

noncomputable def splitArrayLargestSum_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + (Z.quot (right - left) 2))))) (PreH4 : ((retval = (0 : Int)) -> (SplitInfeasible l m (left + (Z.quot (right - left) 2))))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res)) (PreH19 : (retval = (0 : Int))) ,
  (intArray.full arr n l)
  ** ((( &( "ok" ) )) # Int |-> (retval))
  ** ((( &( "mid" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def splitArrayLargestSum_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (ans : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH7 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH8 : ((sum (l)) <= 1000000000)) (PreH9 : (MinimizedMaxSegmentSum l m ans)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= 1000000000)) ,
  (intArray.full arr n l)
|--
  EX res : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (1000000000 <= 1000000000) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ ((0 : Int) <= res) ” &&
  “ (res <= 1000000000) ” &&
  “ (MinimizedMaxSegmentSum l m res) ”
  &&  (intArray.full arr n l)
) ∨
(
forall (l : (List Int)) (n : Int) (m : Int) (ans : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (1 <= m)) (PreH4 : (m <= n)) (PreH5 : (((@Zlength Int) (l)) = n)) (PreH6 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH7 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH8 : ((sum (l)) <= 1000000000)) (PreH9 : (MinimizedMaxSegmentSum l m ans)) (PreH10 : ((0 : Int) <= ans)) (PreH11 : (ans <= 1000000000)) ,
  TT && emp 
|--
  EX res : Int,
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (1000000000 <= 1000000000) ” &&
  “ ((0 : Int) <= 1000000000) ” &&
  “ ((0 : Int) <= res) ” &&
  “ (res <= 1000000000) ” &&
  “ (MinimizedMaxSegmentSum l m res) ”
  &&  emp
)

noncomputable def splitArrayLargestSum_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + (Z.quot (right - left) 2))))) (PreH4 : ((retval = (0 : Int)) -> (SplitInfeasible l m (left + (Z.quot (right - left) 2))))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res)) (PreH19 : (retval ≠ (0 : Int))) ,
  (intArray.full arr n l)
|--
  EX res_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((left + (Z.quot (right - left) 2)) <= 1000000000) ” &&
  “ (left <= (left + (Z.quot (right - left) 2))) ” &&
  “ (left <= res_2) ” &&
  “ (res_2 <= (left + (Z.quot (right - left) 2))) ” &&
  “ (MinimizedMaxSegmentSum l m res_2) ”
  &&  (intArray.full arr n l)
) ∨
(
forall (l : (List Int)) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + (Z.quot (right - left) 2))))) (PreH4 : ((retval = (0 : Int)) -> (SplitInfeasible l m (left + (Z.quot (right - left) 2))))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res)) (PreH19 : (retval ≠ (0 : Int))) ,
  TT && emp 
|--
  EX res_2 : Int,
  “ ((left + (Z.quot (right - left) 2)) <= 1000000000) ” &&
  “ (left <= (left + (Z.quot (right - left) 2))) ” &&
  “ (left <= res_2) ” &&
  “ (res_2 <= (left + (Z.quot (right - left) 2))) ” &&
  “ (MinimizedMaxSegmentSum l m res_2) ”
  &&  emp
)

noncomputable def splitArrayLargestSum_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + (Z.quot (right - left) 2))))) (PreH4 : ((retval = (0 : Int)) -> (SplitInfeasible l m (left + (Z.quot (right - left) 2))))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res)) (PreH19 : (retval = (0 : Int))) ,
  (intArray.full arr n l)
|--
  EX res_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l) ” &&
  “ ((0 : Int) <= ((left + (Z.quot (right - left) 2)) + 1)) ” &&
  “ (right <= 1000000000) ” &&
  “ (((left + (Z.quot (right - left) 2)) + 1) <= right) ” &&
  “ (((left + (Z.quot (right - left) 2)) + 1) <= res_2) ” &&
  “ (res_2 <= right) ” &&
  “ (MinimizedMaxSegmentSum l m res_2) ”
  &&  (intArray.full arr n l)
) ∨
(
forall (l : (List Int)) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) (retval : Int) ,
forall (PreH1 : ((0 : Int) <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (SplitFeasible l m (left + (Z.quot (right - left) 2))))) (PreH4 : ((retval = (0 : Int)) -> (SplitInfeasible l m (left + (Z.quot (right - left) 2))))) (PreH5 : (left < right)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100000)) (PreH8 : (1 <= m)) (PreH9 : (m <= n)) (PreH10 : (((@Zlength Int) (l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH12 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (right <= 1000000000)) (PreH15 : (left <= right)) (PreH16 : (left <= res)) (PreH17 : (res <= right)) (PreH18 : (MinimizedMaxSegmentSum l m res)) (PreH19 : (retval = (0 : Int))) ,
  TT && emp 
|--
  EX res_2 : Int,
  “ ((0 : Int) <= ((left + (Z.quot (right - left) 2)) + 1)) ” &&
  “ (((left + (Z.quot (right - left) 2)) + 1) <= right) ” &&
  “ (((left + (Z.quot (right - left) 2)) + 1) <= res_2) ” &&
  “ (res_2 <= right) ” &&
  “ (MinimizedMaxSegmentSum l m res_2) ”
  &&  emp
)

noncomputable def splitArrayLargestSum_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH8 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res)) ,
  (intArray.full arr n l)
|--
  “ (MinimizedMaxSegmentSum l m left) ”
  &&  (intArray.full arr n l)
) ∨
(
forall (l : (List Int)) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH8 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res)) ,
  TT && emp 
|--
  “ (MinimizedMaxSegmentSum l m left) ”
  &&  emp
)

noncomputable def splitArrayLargestSum_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH8 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res)) ,
  (MinimizedMaxSegmentSum l m left)

noncomputable def splitArrayLargestSum_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH8 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res)) ,
  ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full arr n l)
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((left + (Z.quot (right - left) 2)) <= 1000000000) ” &&
  “ ((0 : Int) <= (left + (Z.quot (right - left) 2))) ”
) ∨
(
forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH6 : (right >= INT_MIN)) (PreH7 : (left >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH11 : (left < right)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= m)) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (l)) = n)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH18 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH19 : ((0 : Int) <= left)) (PreH20 : (right <= 1000000000)) (PreH21 : (left <= right)) (PreH22 : (left <= res)) (PreH23 : (res <= right)) (PreH24 : (MinimizedMaxSegmentSum l m res)) ,
  ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full arr n l)
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((0 : Int) <= (left + (Z.quot (right - left) 2))) ” &&
  “ ((left + (Z.quot (right - left) 2)) <= 1000000000) ”
)

noncomputable def splitArrayLargestSum_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH6 : (right >= INT_MIN)) (PreH7 : (left >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH11 : (left < right)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= m)) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (l)) = n)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH18 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH19 : ((0 : Int) <= left)) (PreH20 : (right <= 1000000000)) (PreH21 : (left <= right)) (PreH22 : (left <= res)) (PreH23 : (res <= right)) (PreH24 : (MinimizedMaxSegmentSum l m res)) ,
  ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full arr n l)
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((0 : Int) <= (left + (Z.quot (right - left) 2))) ”

noncomputable def splitArrayLargestSum_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) ,
forall (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((left + (Z.quot (right - left) 2)) <= INT_MAX)) (PreH6 : (right >= INT_MIN)) (PreH7 : (left >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((left + (Z.quot (right - left) 2)) >= INT_MIN)) (PreH11 : (left < right)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100000)) (PreH14 : (1 <= m)) (PreH15 : (m <= n)) (PreH16 : (((@Zlength Int) (l)) = n)) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH18 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH19 : ((0 : Int) <= left)) (PreH20 : (right <= 1000000000)) (PreH21 : (left <= right)) (PreH22 : (left <= res)) (PreH23 : (res <= right)) (PreH24 : (MinimizedMaxSegmentSum l m res)) ,
  ((( &( "ok" ) )) # Int |->_)
  ** ((( &( "mid" ) )) # Int |-> ((left + (Z.quot (right - left) 2))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "m" ) )) # Int |-> (m))
  ** (intArray.full arr n l)
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((left + (Z.quot (right - left) 2)) <= 1000000000) ”

noncomputable def splitArrayLargestSum_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (m : Int) (res : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (1 <= m)) (PreH5 : (m <= n)) (PreH6 : (((@Zlength Int) (l)) = n)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l)) (PreH8 : ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (right <= 1000000000)) (PreH11 : (left <= right)) (PreH12 : (left <= res)) (PreH13 : (res <= right)) (PreH14 : (MinimizedMaxSegmentSum l m res)) ,
  (intArray.full arr n l)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ ((0 : Int) <= (left + (Z.quot (right - left) 2))) ” &&
  “ ((left + (Z.quot (right - left) 2)) <= 1000000000) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l) ” &&
  “ (left < right) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (1 <= m) ” &&
  “ (m <= n) ” &&
  “ (((@Zlength Int) (l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GT.gt (α := Int)) (100000000)) l) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (right <= 1000000000) ” &&
  “ (left <= right) ” &&
  “ (left <= res) ” &&
  “ (res <= right) ” &&
  “ (MinimizedMaxSegmentSum l m res) ”
  &&  (intArray.full arr n l)

noncomputable def splitArrayLargestSum_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  splitArrayLargestSum_partial_solve_wit_1_pure (programVariables := programVariables) -> splitArrayLargestSum_partial_solve_wit_1_aux (programVariables := programVariables)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_check_safety_wit_1 : check_safety_wit_1 (programVariables := programVariables)
  proof_of_check_safety_wit_2 : check_safety_wit_2 (programVariables := programVariables)
  proof_of_check_safety_wit_3 : check_safety_wit_3 (programVariables := programVariables)
  proof_of_check_safety_wit_4 : check_safety_wit_4 (programVariables := programVariables)
  proof_of_check_safety_wit_5 : check_safety_wit_5 (programVariables := programVariables)
  proof_of_check_safety_wit_6 : check_safety_wit_6 (programVariables := programVariables)
  proof_of_check_safety_wit_7 : check_safety_wit_7 (programVariables := programVariables)
  proof_of_check_safety_wit_8 : check_safety_wit_8 (programVariables := programVariables)
  proof_of_check_safety_wit_9 : check_safety_wit_9 (programVariables := programVariables)
  proof_of_check_safety_wit_10 : check_safety_wit_10 (programVariables := programVariables)
  proof_of_check_safety_wit_11 : check_safety_wit_11 (programVariables := programVariables)
  proof_of_check_safety_wit_12 : check_safety_wit_12 (programVariables := programVariables)
  proof_of_check_safety_wit_13 : check_safety_wit_13 (programVariables := programVariables)
  proof_of_check_safety_wit_14 : check_safety_wit_14 (programVariables := programVariables)
  proof_of_check_partial_solve_wit_1 : check_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_splitArrayLargestSum_safety_wit_1 : splitArrayLargestSum_safety_wit_1 (programVariables := programVariables)
  proof_of_splitArrayLargestSum_safety_wit_2 : splitArrayLargestSum_safety_wit_2 (programVariables := programVariables)
  proof_of_splitArrayLargestSum_safety_wit_4 : splitArrayLargestSum_safety_wit_4 (programVariables := programVariables)
  proof_of_splitArrayLargestSum_safety_wit_5 : splitArrayLargestSum_safety_wit_5 (programVariables := programVariables)
  proof_of_splitArrayLargestSum_safety_wit_6 : splitArrayLargestSum_safety_wit_6 (programVariables := programVariables)
  proof_of_splitArrayLargestSum_safety_wit_8 : splitArrayLargestSum_safety_wit_8 (programVariables := programVariables)
  proof_of_splitArrayLargestSum_partial_solve_wit_1 : splitArrayLargestSum_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_check_entail_wit_1 : check_entail_wit_1 (programVariables := programVariables)
  proof_of_check_entail_wit_2_1 : check_entail_wit_2_1 (programVariables := programVariables)
  proof_of_check_entail_wit_2_2 : check_entail_wit_2_2 (programVariables := programVariables)
  proof_of_check_return_wit_1 : check_return_wit_1 (programVariables := programVariables)
  proof_of_check_return_wit_2 : check_return_wit_2 (programVariables := programVariables)
  proof_of_check_return_wit_3 : check_return_wit_3 (programVariables := programVariables)
  proof_of_splitArrayLargestSum_safety_wit_3 : splitArrayLargestSum_safety_wit_3 (programVariables := programVariables)
  proof_of_splitArrayLargestSum_safety_wit_7 : splitArrayLargestSum_safety_wit_7 (programVariables := programVariables)
  proof_of_splitArrayLargestSum_entail_wit_1 : splitArrayLargestSum_entail_wit_1 (programVariables := programVariables)
  proof_of_splitArrayLargestSum_entail_wit_2_1 : splitArrayLargestSum_entail_wit_2_1 (programVariables := programVariables)
  proof_of_splitArrayLargestSum_entail_wit_2_2 : splitArrayLargestSum_entail_wit_2_2 (programVariables := programVariables)
  proof_of_splitArrayLargestSum_return_wit_1 : splitArrayLargestSum_return_wit_1 (programVariables := programVariables)
  proof_of_splitArrayLargestSum_partial_solve_wit_1_pure : splitArrayLargestSum_partial_solve_wit_1_pure (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.split_array_largest_sum.split_array_largest_sum_goal
