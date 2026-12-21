import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program_spec
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance P032_1561C_deep_down_below_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def sift_caves_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements_now)) = n)) (PreH4 : (((@Zlength Int) (gains_now)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 <= hi)) (PreH8 : (hi < n)) (PreH9 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH10 : (((2 * root_2) + 1) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH13 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH14 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * root_2) + 1)) ”

noncomputable def sift_caves_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements_now)) = n)) (PreH4 : (((@Zlength Int) (gains_now)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= root)) (PreH7 : (root <= hi)) (PreH8 : (hi < n)) (PreH9 : ((0 : Int) <= ((2 * root) + 1))) (PreH10 : (((2 * root) + 1) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH13 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (((2 * root) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * root) + 1)) ”

noncomputable def sift_caves_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements_now)) = n)) (PreH4 : (((@Zlength Int) (gains_now)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 <= hi)) (PreH8 : (hi < n)) (PreH9 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH10 : (((2 * root_2) + 1) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH13 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH14 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((2 * root_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * root_2)) ”

noncomputable def sift_caves_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements_now)) = n)) (PreH4 : (((@Zlength Int) (gains_now)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= root)) (PreH7 : (root <= hi)) (PreH8 : (hi < n)) (PreH9 : ((0 : Int) <= ((2 * root) + 1))) (PreH10 : (((2 * root) + 1) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH13 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((2 * root) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * root)) ”

noncomputable def sift_caves_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements_now)) = n)) (PreH4 : (((@Zlength Int) (gains_now)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= root)) (PreH7 : (root <= hi)) (PreH8 : (hi < n)) (PreH9 : ((0 : Int) <= ((2 * root) + 1))) (PreH10 : (((2 * root) + 1) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH13 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def sift_caves_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements_now)) = n)) (PreH4 : (((@Zlength Int) (gains_now)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 <= hi)) (PreH8 : (hi < n)) (PreH9 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH10 : (((2 * root_2) + 1) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH13 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH14 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def sift_caves_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements_now)) = n)) (PreH4 : (((@Zlength Int) (gains_now)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= root)) (PreH7 : (root <= hi)) (PreH8 : (hi < n)) (PreH9 : ((0 : Int) <= ((2 * root) + 1))) (PreH10 : (((2 * root) + 1) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH13 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_caves_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements_now)) = n)) (PreH4 : (((@Zlength Int) (gains_now)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 <= hi)) (PreH8 : (hi < n)) (PreH9 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH10 : (((2 * root_2) + 1) <= INT_MAX)) (PreH11 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH12 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH13 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH14 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_caves_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : (((2 * root) + 1) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root) + 1))) (PreH11 : (((2 * root) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "child" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (((2 * root) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * root) + 1)) ”

noncomputable def sift_caves_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : (((2 * root) + 1) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root) + 1))) (PreH11 : (((2 * root) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "child" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((2 * root) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * root)) ”

noncomputable def sift_caves_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : (((2 * root) + 1) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root) + 1))) (PreH11 : (((2 * root) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "child" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def sift_caves_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : (((2 * root) + 1) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root) + 1))) (PreH11 : (((2 * root) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "child" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_caves_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH11 : (((2 * root_2) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH14 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH15 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "child" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((2 * root_2) + 1)) ”

noncomputable def sift_caves_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH11 : (((2 * root_2) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH14 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH15 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "child" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((2 * root_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (2 * root_2)) ”

noncomputable def sift_caves_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH11 : (((2 * root_2) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH14 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH15 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "child" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def sift_caves_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH11 : (((2 * root_2) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH14 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH15 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "child" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_caves_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH11 : (((2 * root_2) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH14 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH15 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((((2 * root_2) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((2 * root_2) + 1) + 1)) ”

noncomputable def sift_caves_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : (((2 * root) + 1) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root) + 1))) (PreH11 : (((2 * root) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "child" ) )) # Int |-> (((2 * root) + 1)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((((2 * root) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((2 * root) + 1) + 1)) ”

noncomputable def sift_caves_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : (((2 * root) + 1) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root) + 1))) (PreH11 : (((2 * root) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "child" ) )) # Int |-> (((2 * root) + 1)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_caves_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH11 : (((2 * root_2) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH14 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH15 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_caves_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : ((((2 * root) + 1) + 1) <= hi)) (PreH2 : (((2 * root) + 1) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root)) (PreH9 : (root <= hi)) (PreH10 : (hi < n)) (PreH11 : ((0 : Int) <= ((2 * root) + 1))) (PreH12 : (((2 * root) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root) + 1)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full gain n gains_now)
|--
  “ ((((2 * root) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((2 * root) + 1) + 1)) ”

noncomputable def sift_caves_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) <= hi)) (PreH2 : (((2 * root_2) + 1) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= hi)) (PreH10 : (hi < n)) (PreH11 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH12 : (((2 * root_2) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH15 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH18 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full gain n gains_now)
|--
  “ ((((2 * root_2) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((2 * root_2) + 1) + 1)) ”

noncomputable def sift_caves_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) <= hi)) (PreH2 : (((2 * root_2) + 1) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= hi)) (PreH10 : (hi < n)) (PreH11 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH12 : (((2 * root_2) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH15 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH18 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_caves_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : ((((2 * root) + 1) + 1) <= hi)) (PreH2 : (((2 * root) + 1) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root)) (PreH9 : (root <= hi)) (PreH10 : (hi < n)) (PreH11 : ((0 : Int) <= ((2 * root) + 1))) (PreH12 : (((2 * root) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root) + 1)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_caves_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : ((Znth ((2 * root) + 1) requirements_now (0 : Int)) < (Znth (((2 * root) + 1) + 1) requirements_now (0 : Int)))) (PreH2 : ((((2 * root) + 1) + 1) <= hi)) (PreH3 : (((2 * root) + 1) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root)) (PreH10 : (root <= hi)) (PreH11 : (hi < n)) (PreH12 : ((0 : Int) <= ((2 * root) + 1))) (PreH13 : (((2 * root) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root) + 1)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full gain n gains_now)
|--
  “ ((((2 * root) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((2 * root) + 1) + 1)) ”

noncomputable def sift_caves_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : ((Znth ((2 * root) + 1) requirements_now (0 : Int)) < (Znth (((2 * root) + 1) + 1) requirements_now (0 : Int)))) (PreH2 : ((((2 * root) + 1) + 1) <= hi)) (PreH3 : (((2 * root) + 1) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root)) (PreH10 : (root <= hi)) (PreH11 : (hi < n)) (PreH12 : ((0 : Int) <= ((2 * root) + 1))) (PreH13 : (((2 * root) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root) + 1)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_caves_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) < (Znth (((2 * root_2) + 1) + 1) requirements_now (0 : Int)))) (PreH2 : ((((2 * root_2) + 1) + 1) <= hi)) (PreH3 : (((2 * root_2) + 1) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= hi)) (PreH11 : (hi < n)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH17 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH18 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH19 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full gain n gains_now)
|--
  “ ((((2 * root_2) + 1) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((2 * root_2) + 1) + 1)) ”

noncomputable def sift_caves_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) < (Znth (((2 * root_2) + 1) + 1) requirements_now (0 : Int)))) (PreH2 : ((((2 * root_2) + 1) + 1) <= hi)) (PreH3 : (((2 * root_2) + 1) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= hi)) (PreH11 : (hi < n)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH17 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH18 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH19 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** ((( &( "child" ) )) # Int |-> (((2 * root_2) + 1)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sift_caves_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= hi)) (PreH7 : (hi < n)) (PreH8 : (HeapOrderedExceptAtFrom requirements root hi root)) ,
  (int64Array.full req n requirements)
  ** (int64Array.full gain n gains)
|--
  (EX requirements_now : (List Int), EX gains_now : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now))
  ||
  (EX requirements_now : (List Int), EX gains_now : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ ((((2 * root) + 1) <= hi) -> ((Znth ((2 * root) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root - 1) 2) requirements_now (0 : Int)))) ” &&
  “ ((((2 * root) + 2) <= hi) -> ((Znth ((2 * root) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root - 1) 2) requirements_now (0 : Int)))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now))

noncomputable def sift_caves_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : ((Znth ((2 * root) + 1) requirements_now (0 : Int)) < (Znth (((2 * root) + 1) + 1) requirements_now (0 : Int)))) (PreH2 : ((((2 * root) + 1) + 1) <= hi)) (PreH3 : (((2 * root) + 1) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root)) (PreH10 : (root <= hi)) (PreH11 : (hi < n)) (PreH12 : ((0 : Int) <= ((2 * root) + 1))) (PreH13 : (((2 * root) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= (((2 * root) + 1) + 1)) ” &&
  “ ((((2 * root) + 1) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi (((2 * root) + 1) + 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))
  ||
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= (((2 * root) + 1) + 1)) ” &&
  “ ((((2 * root) + 1) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi (((2 * root) + 1) + 1)) ” &&
  “ ((Znth (((2 * root) + 1) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root - 1) 2) requirements_now_2 (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))

noncomputable def sift_caves_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) < (Znth (((2 * root_2) + 1) + 1) requirements_now (0 : Int)))) (PreH2 : ((((2 * root_2) + 1) + 1) <= hi)) (PreH3 : (((2 * root_2) + 1) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= hi)) (PreH11 : (hi < n)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH17 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH18 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH19 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full gain n gains_now)
|--
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= (((2 * root_2) + 1) + 1)) ” &&
  “ ((((2 * root_2) + 1) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi (((2 * root_2) + 1) + 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))
  ||
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int), EX root_3 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_3) ” &&
  “ (root_3 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= (((2 * root_2) + 1) + 1)) ” &&
  “ ((((2 * root_2) + 1) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root_3 hi (((2 * root_2) + 1) + 1)) ” &&
  “ ((Znth (((2 * root_2) + 1) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root_3 - 1) 2) requirements_now_2 (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root_3) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int |-> (root_3))
  ** (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))

noncomputable def sift_caves_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) > hi)) (PreH2 : (((2 * root_2) + 1) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= hi)) (PreH10 : (hi < n)) (PreH11 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH12 : (((2 * root_2) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH15 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH18 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root_2) + 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))
  ||
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int), EX root_3 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_3) ” &&
  “ (root_3 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root_3 hi ((2 * root_2) + 1)) ” &&
  “ ((Znth ((2 * root_2) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root_3 - 1) 2) requirements_now_2 (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root_3) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int |-> (root_3))
  ** (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))

noncomputable def sift_caves_entail_wit_2_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : ((((2 * root) + 1) + 1) > hi)) (PreH2 : (((2 * root) + 1) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root)) (PreH9 : (root <= hi)) (PreH10 : (hi < n)) (PreH11 : ((0 : Int) <= ((2 * root) + 1))) (PreH12 : (((2 * root) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root) + 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))
  ||
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root) + 1)) ” &&
  “ ((Znth ((2 * root) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root - 1) 2) requirements_now_2 (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))

noncomputable def sift_caves_entail_wit_2_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : ((Znth ((2 * root) + 1) requirements_now (0 : Int)) >= (Znth (((2 * root) + 1) + 1) requirements_now (0 : Int)))) (PreH2 : ((((2 * root) + 1) + 1) <= hi)) (PreH3 : (((2 * root) + 1) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root)) (PreH10 : (root <= hi)) (PreH11 : (hi < n)) (PreH12 : ((0 : Int) <= ((2 * root) + 1))) (PreH13 : (((2 * root) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root) + 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))
  ||
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root) + 1)) ” &&
  “ ((Znth ((2 * root) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root - 1) 2) requirements_now_2 (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))

noncomputable def sift_caves_entail_wit_2_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) >= (Znth (((2 * root_2) + 1) + 1) requirements_now (0 : Int)))) (PreH2 : ((((2 * root_2) + 1) + 1) <= hi)) (PreH3 : (((2 * root_2) + 1) <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100000)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= root)) (PreH9 : (root <= root_2)) (PreH10 : (root_2 <= hi)) (PreH11 : (hi < n)) (PreH12 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH13 : (((2 * root_2) + 1) <= INT_MAX)) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH17 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH18 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH19 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** ((( &( "root" ) )) # Int |-> (root_2))
  ** (int64Array.full gain n gains_now)
|--
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root hi ((2 * root_2) + 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))
  ||
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int), EX root_3 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_3) ” &&
  “ (root_3 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= hi) ” &&
  “ (SelectedLargerChild requirements_now_2 root_3 hi ((2 * root_2) + 1)) ” &&
  “ ((Znth ((2 * root_2) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root_3 - 1) 2) requirements_now_2 (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root_3) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int |-> (root_3))
  ** (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))

noncomputable def sift_caves_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full gain n ((@replace_Znth Int) (child) ((Znth root gains_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child gains_now (0 : Int))) (gains_now)))))
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))
  ** ((( &( "t" ) )) # Int64 |-> ((Znth root gains_now (0 : Int))))
  ** ((( &( "child" ) )) # Int |-> (child))
|--
  EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int), EX child_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root < child_2) ” &&
  “ (child_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi child_2) ” &&
  “ ((((2 * child_2) + 1) <= hi) -> ((Znth ((2 * child_2) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (child_2 - 1) 2) requirements_now_2 (0 : Int)))) ” &&
  “ ((((2 * child_2) + 2) <= hi) -> ((Znth ((2 * child_2) + 2) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (child_2 - 1) 2) requirements_now_2 (0 : Int)))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "child" ) )) # Int |-> (child_2))
  ** (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2)
  ** ((( &( "t" ) )) # Int64 |->_)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  TT && emp 
|--
  “ (((@sublist Int) ((hi + 1)) (n) (((@replace_Znth Int) (child) ((Znth root gains_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child gains_now (0 : Int))) (gains_now)))))) = ((@sublist Int) ((hi + 1)) (n) (gains))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ ((((2 * child) + 2) <= hi) -> ((Znth ((2 * child) + 2) ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)) <= (Znth (Z.quot (child - 1) 2) ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)))) ” &&
  “ ((((2 * child) + 1) <= hi) -> ((Znth ((2 * child) + 1) ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)) <= (Znth (Z.quot (child - 1) 2) ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)))) ” &&
  “ (HeapOrderedExceptAtFrom ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) root hi child) ” &&
  “ (ParallelPermutation requirements gains ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) ((@replace_Znth Int) (child) ((Znth root gains_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child gains_now (0 : Int))) (gains_now))))) ” &&
  “ (root < child) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root gains_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child gains_now (0 : Int))) (gains_now)))))) = n) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))) = n) ”
  &&  emp
)

noncomputable def sift_caves_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (((@sublist Int) ((hi + 1)) (n) (((@replace_Znth Int) (child) ((Znth root gains_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child gains_now (0 : Int))) (gains_now)))))) = ((@sublist Int) ((hi + 1)) (n) (gains)))

noncomputable def sift_caves_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (((@sublist Int) ((hi + 1)) (n) (((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))) = ((@sublist Int) ((hi + 1)) (n) (requirements)))

noncomputable def sift_caves_entail_wit_3_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((((2 * child) + 2) <= hi) -> ((Znth ((2 * child) + 2) ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)) <= (Znth (Z.quot (child - 1) 2) ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int))))

noncomputable def sift_caves_entail_wit_3_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((((2 * child) + 1) <= hi) -> ((Znth ((2 * child) + 1) ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)) <= (Znth (Z.quot (child - 1) 2) ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int))))

noncomputable def sift_caves_entail_wit_3_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (HeapOrderedExceptAtFrom ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) root hi child)

noncomputable def sift_caves_entail_wit_3_1_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (ParallelPermutation requirements gains ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))) ((@replace_Znth Int) (child) ((Znth root gains_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child gains_now (0 : Int))) (gains_now)))))

noncomputable def sift_caves_entail_wit_3_1_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (root < child)

noncomputable def sift_caves_entail_wit_3_1_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root gains_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child gains_now (0 : Int))) (gains_now)))))) = n)

noncomputable def sift_caves_entail_wit_3_1_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))) = n)

noncomputable def sift_caves_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full gain n ((@replace_Znth Int) (child) ((Znth root_2 gains_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child gains_now (0 : Int))) (gains_now)))))
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))
  ** ((( &( "t" ) )) # Int64 |-> ((Znth root_2 gains_now (0 : Int))))
  ** ((( &( "child" ) )) # Int |-> (child))
|--
  EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int), EX child_2 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 < child_2) ” &&
  “ (child_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi child_2) ” &&
  “ ((((2 * child_2) + 1) <= hi) -> ((Znth ((2 * child_2) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (child_2 - 1) 2) requirements_now_2 (0 : Int)))) ” &&
  “ ((((2 * child_2) + 2) <= hi) -> ((Znth ((2 * child_2) + 2) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (child_2 - 1) 2) requirements_now_2 (0 : Int)))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "child" ) )) # Int |-> (child_2))
  ** (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2)
  ** ((( &( "t" ) )) # Int64 |->_)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  TT && emp 
|--
  “ (((@sublist Int) ((hi + 1)) (n) (((@replace_Znth Int) (child) ((Znth root_2 gains_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child gains_now (0 : Int))) (gains_now)))))) = ((@sublist Int) ((hi + 1)) (n) (gains))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ ((((2 * child) + 2) <= hi) -> ((Znth ((2 * child) + 2) ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)) <= (Znth (Z.quot (child - 1) 2) ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)))) ” &&
  “ ((((2 * child) + 1) <= hi) -> ((Znth ((2 * child) + 1) ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)) <= (Znth (Z.quot (child - 1) 2) ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)))) ” &&
  “ (HeapOrderedExceptAtFrom ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) root hi child) ” &&
  “ (ParallelPermutation requirements gains ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) ((@replace_Znth Int) (child) ((Znth root_2 gains_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child gains_now (0 : Int))) (gains_now))))) ” &&
  “ (root_2 < child) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root_2 gains_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child gains_now (0 : Int))) (gains_now)))))) = n) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))) = n) ”
  &&  emp
)

noncomputable def sift_caves_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (((@sublist Int) ((hi + 1)) (n) (((@replace_Znth Int) (child) ((Znth root_2 gains_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child gains_now (0 : Int))) (gains_now)))))) = ((@sublist Int) ((hi + 1)) (n) (gains)))

noncomputable def sift_caves_entail_wit_3_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (((@sublist Int) ((hi + 1)) (n) (((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))) = ((@sublist Int) ((hi + 1)) (n) (requirements)))

noncomputable def sift_caves_entail_wit_3_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((((2 * child) + 2) <= hi) -> ((Znth ((2 * child) + 2) ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)) <= (Znth (Z.quot (child - 1) 2) ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int))))

noncomputable def sift_caves_entail_wit_3_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((((2 * child) + 1) <= hi) -> ((Znth ((2 * child) + 1) ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int)) <= (Znth (Z.quot (child - 1) 2) ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) (0 : Int))))

noncomputable def sift_caves_entail_wit_3_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (HeapOrderedExceptAtFrom ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) root hi child)

noncomputable def sift_caves_entail_wit_3_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (ParallelPermutation requirements gains ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))) ((@replace_Znth Int) (child) ((Znth root_2 gains_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child gains_now (0 : Int))) (gains_now)))))

noncomputable def sift_caves_entail_wit_3_2_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (root_2 < child)

noncomputable def sift_caves_entail_wit_3_2_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root_2 gains_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child gains_now (0 : Int))) (gains_now)))))) = n)

noncomputable def sift_caves_entail_wit_3_2_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (((@Zlength Int) (((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))) = n)

noncomputable def sift_caves_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements_now)) = n)) (PreH4 : (((@Zlength Int) (gains_now)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 < root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH11 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH12 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH13 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))
  ||
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ ((((2 * root) + 1) <= hi) -> ((Znth ((2 * root) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root - 1) 2) requirements_now_2 (0 : Int)))) ” &&
  “ ((((2 * root) + 2) <= hi) -> ((Znth ((2 * root) + 2) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root - 1) 2) requirements_now_2 (0 : Int)))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))

noncomputable def sift_caves_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements_now)) = n)) (PreH4 : (((@Zlength Int) (gains_now)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 < child)) (PreH8 : (child <= hi)) (PreH9 : (hi < n)) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH11 : (HeapOrderedExceptAtFrom requirements_now root hi child)) (PreH12 : ((((2 * child) + 1) <= hi) -> ((Znth ((2 * child) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (child - 1) 2) requirements_now (0 : Int))))) (PreH13 : ((((2 * child) + 2) <= hi) -> ((Znth ((2 * child) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (child - 1) 2) requirements_now (0 : Int))))) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  ((( &( "root" ) )) # Int |-> (child))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))
  ||
  (EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int), EX root_3 : Int,
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_3) ” &&
  “ (root_3 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root_3) + 1)) ” &&
  “ (((2 * root_3) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root hi root_3) ” &&
  “ ((((2 * root_3) + 1) <= hi) -> ((Znth ((2 * root_3) + 1) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root_3 - 1) 2) requirements_now_2 (0 : Int)))) ” &&
  “ ((((2 * root_3) + 2) <= hi) -> ((Znth ((2 * root_3) + 2) requirements_now_2 (0 : Int)) <= (Znth (Z.quot (root_3 - 1) 2) requirements_now_2 (0 : Int)))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now_2)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now_2)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  ((( &( "root" ) )) # Int |-> (root_3))
  ** (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2))

noncomputable def sift_caves_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) >= (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  EX requirements_after : (List Int), EX gains_after : (List Int),
  “ (((@Zlength Int) (requirements_after)) = n) ” &&
  “ (((@Zlength Int) (gains_after)) = n) ” &&
  “ (ParallelPermutation requirements gains requirements_after gains_after) ” &&
  “ (HeapParentsFrom requirements_after root hi) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_after)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_after)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) >= (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  TT && emp 
|--
  “ (HeapParentsFrom requirements_now root hi) ”
  &&  emp
)

noncomputable def sift_caves_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) >= (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (HeapParentsFrom requirements_now root hi)

noncomputable def sift_caves_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) >= (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  EX requirements_after : (List Int), EX gains_after : (List Int),
  “ (((@Zlength Int) (requirements_after)) = n) ” &&
  “ (((@Zlength Int) (gains_after)) = n) ” &&
  “ (ParallelPermutation requirements gains requirements_after gains_after) ” &&
  “ (HeapParentsFrom requirements_after root hi) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_after)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_after)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) >= (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  TT && emp 
|--
  “ (HeapParentsFrom requirements_now root hi) ”
  &&  emp
)

noncomputable def sift_caves_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) >= (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (HeapParentsFrom requirements_now root hi)

noncomputable def sift_caves_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : (((2 * root) + 1) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root) + 1))) (PreH11 : (((2 * root) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  EX requirements_after : (List Int), EX gains_after : (List Int),
  “ (((@Zlength Int) (requirements_after)) = n) ” &&
  “ (((@Zlength Int) (gains_after)) = n) ” &&
  “ (ParallelPermutation requirements gains requirements_after gains_after) ” &&
  “ (HeapParentsFrom requirements_after root hi) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_after)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_after)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : (((2 * root) + 1) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root) + 1))) (PreH11 : (((2 * root) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  TT && emp 
|--
  “ (HeapParentsFrom requirements_now root hi) ”
  &&  emp
)

noncomputable def sift_caves_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : (((2 * root) + 1) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root) + 1))) (PreH11 : (((2 * root) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (HeapParentsFrom requirements_now root hi)

noncomputable def sift_caves_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH11 : (((2 * root_2) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH14 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH15 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  EX requirements_after : (List Int), EX gains_after : (List Int),
  “ (((@Zlength Int) (requirements_after)) = n) ” &&
  “ (((@Zlength Int) (gains_after)) = n) ” &&
  “ (ParallelPermutation requirements gains requirements_after gains_after) ” &&
  “ (HeapParentsFrom requirements_after root hi) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_after)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_after)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH11 : (((2 * root_2) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH14 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH15 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  TT && emp 
|--
  “ (HeapParentsFrom requirements_now root hi) ”
  &&  emp
)

noncomputable def sift_caves_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : (((2 * root_2) + 1) > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH11 : (((2 * root_2) + 1) <= INT_MAX)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH14 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH15 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (HeapParentsFrom requirements_now root hi)

noncomputable def sift_caves_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) <= hi)) (PreH2 : (((2 * root_2) + 1) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= hi)) (PreH10 : (hi < n)) (PreH11 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH12 : (((2 * root_2) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH15 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH18 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((((2 * root_2) + 1) + 1) <= hi) ” &&
  “ (((2 * root_2) + 1) <= hi) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2) ” &&
  “ ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) ” &&
  “ ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + (((2 * root_2) + 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int))))
  ** (int64Array.missing_i req ((2 * root_2) + 1) (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : ((((2 * root) + 1) + 1) <= hi)) (PreH2 : (((2 * root) + 1) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root)) (PreH9 : (root <= hi)) (PreH10 : (hi < n)) (PreH11 : ((0 : Int) <= ((2 * root) + 1))) (PreH12 : (((2 * root) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((((2 * root) + 1) + 1) <= hi) ” &&
  “ (((2 * root) + 1) <= hi) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + (((2 * root) + 1) * sizeof(INT64)))) # Int64 |-> ((Znth ((2 * root) + 1) requirements_now (0 : Int))))
  ** (int64Array.missing_i req ((2 * root) + 1) (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) ,
forall (PreH1 : ((((2 * root_2) + 1) + 1) <= hi)) (PreH2 : (((2 * root_2) + 1) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root_2)) (PreH9 : (root_2 <= hi)) (PreH10 : (hi < n)) (PreH11 : ((0 : Int) <= ((2 * root_2) + 1))) (PreH12 : (((2 * root_2) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH15 : ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH16 : ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH18 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((((2 * root_2) + 1) + 1) <= hi) ” &&
  “ (((2 * root_2) + 1) <= hi) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root_2) + 1)) ” &&
  “ (((2 * root_2) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2) ” &&
  “ ((((2 * root_2) + 1) <= hi) -> ((Znth ((2 * root_2) + 1) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) ” &&
  “ ((((2 * root_2) + 2) <= hi) -> ((Znth ((2 * root_2) + 2) requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + ((((2 * root_2) + 1) + 1) * sizeof(INT64)))) # Int64 |-> ((Znth (((2 * root_2) + 1) + 1) requirements_now (0 : Int))))
  ** (int64Array.missing_i req (((2 * root_2) + 1) + 1) (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) ,
forall (PreH1 : ((((2 * root) + 1) + 1) <= hi)) (PreH2 : (((2 * root) + 1) <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= root)) (PreH9 : (root <= hi)) (PreH10 : (hi < n)) (PreH11 : ((0 : Int) <= ((2 * root) + 1))) (PreH12 : (((2 * root) + 1) <= INT_MAX)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((((2 * root) + 1) + 1) <= hi) ” &&
  “ (((2 * root) + 1) <= hi) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= ((2 * root) + 1)) ” &&
  “ (((2 * root) + 1) <= INT_MAX) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + ((((2 * root) + 1) + 1) * sizeof(INT64)))) # Int64 |-> ((Znth (((2 * root) + 1) + 1) requirements_now (0 : Int))))
  ** (int64Array.missing_i req (((2 * root) + 1) + 1) (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements_now)) = n)) (PreH4 : (((@Zlength Int) (gains_now)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= root)) (PreH7 : (root <= hi)) (PreH8 : (hi < n)) (PreH9 : ((0 : Int) <= child)) (PreH10 : (child <= hi)) (PreH11 : (SelectedLargerChild requirements_now root hi child)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root hi child) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + (root * sizeof(INT64)))) # Int64 |-> ((Znth root requirements_now (0 : Int))))
  ** (int64Array.missing_i req root (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements_now)) = n)) (PreH4 : (((@Zlength Int) (gains_now)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 <= hi)) (PreH8 : (hi < n)) (PreH9 : ((0 : Int) <= child)) (PreH10 : (child <= hi)) (PreH11 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH12 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root_2 hi child) ” &&
  “ ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + (root_2 * sizeof(INT64)))) # Int64 |-> ((Znth root_2 requirements_now (0 : Int))))
  ** (int64Array.missing_i req root_2 (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements_now)) = n)) (PreH4 : (((@Zlength Int) (gains_now)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= root)) (PreH7 : (root <= hi)) (PreH8 : (hi < n)) (PreH9 : ((0 : Int) <= child)) (PreH10 : (child <= hi)) (PreH11 : (SelectedLargerChild requirements_now root hi child)) (PreH12 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH13 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH14 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root hi child) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + (child * sizeof(INT64)))) # Int64 |-> ((Znth child requirements_now (0 : Int))))
  ** (int64Array.missing_i req child (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements_now)) = n)) (PreH4 : (((@Zlength Int) (gains_now)) = n)) (PreH5 : ((0 : Int) <= root)) (PreH6 : (root <= root_2)) (PreH7 : (root_2 <= hi)) (PreH8 : (hi < n)) (PreH9 : ((0 : Int) <= child)) (PreH10 : (child <= hi)) (PreH11 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH12 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root_2 hi child) ” &&
  “ ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + (child * sizeof(INT64)))) # Int64 |-> ((Znth child requirements_now (0 : Int))))
  ** (int64Array.missing_i req child (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root hi child) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + (root * sizeof(INT64)))) # Int64 |-> ((Znth root requirements_now (0 : Int))))
  ** (int64Array.missing_i req root (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root_2 hi child) ” &&
  “ ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + (root_2 * sizeof(INT64)))) # Int64 |-> ((Znth root_2 requirements_now (0 : Int))))
  ** (int64Array.missing_i req root_2 (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root hi child) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + (child * sizeof(INT64)))) # Int64 |-> ((Znth child requirements_now (0 : Int))))
  ** (int64Array.missing_i req child (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root hi child) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + (root * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i req root (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root_2 hi child) ” &&
  “ ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + (child * sizeof(INT64)))) # Int64 |-> ((Znth child requirements_now (0 : Int))))
  ** (int64Array.missing_i req child (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root_2 hi child) ” &&
  “ ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + (root_2 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i req root_2 (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n ((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))
  ** (int64Array.full gain n gains_now)
|--
  “ ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root hi child) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + (child * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i req child (0 : Int) n ((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n ((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))
  ** (int64Array.full gain n gains_now)
|--
  “ ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root_2 hi child) ” &&
  “ ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((req + (child * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i req child (0 : Int) n ((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))
  ** (int64Array.full gain n gains_now)

noncomputable def sift_caves_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))
  ** (int64Array.full gain n gains_now)
|--
  “ ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root hi child) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((gain + (root * sizeof(INT64)))) # Int64 |-> ((Znth root gains_now (0 : Int))))
  ** (int64Array.missing_i gain root (0 : Int) n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))

noncomputable def sift_caves_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))
  ** (int64Array.full gain n gains_now)
|--
  “ ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root_2 hi child) ” &&
  “ ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((gain + (root_2 * sizeof(INT64)))) # Int64 |-> ((Znth root_2 gains_now (0 : Int))))
  ** (int64Array.missing_i gain root_2 (0 : Int) n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))

noncomputable def sift_caves_partial_solve_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full gain n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))
|--
  “ ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root hi child) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((gain + (child * sizeof(INT64)))) # Int64 |-> ((Znth child gains_now (0 : Int))))
  ** (int64Array.missing_i gain child (0 : Int) n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))

noncomputable def sift_caves_partial_solve_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full gain n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))
|--
  “ ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root hi child) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((gain + (root * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i gain root (0 : Int) n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))

noncomputable def sift_caves_partial_solve_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full gain n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))
|--
  “ ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root_2 hi child) ” &&
  “ ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((gain + (child * sizeof(INT64)))) # Int64 |-> ((Znth child gains_now (0 : Int))))
  ** (int64Array.missing_i gain child (0 : Int) n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))

noncomputable def sift_caves_partial_solve_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full gain n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))
|--
  “ ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root_2 hi child) ” &&
  “ ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((gain + (root_2 * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i gain root_2 (0 : Int) n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))

noncomputable def sift_caves_partial_solve_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (child : Int) ,
forall (PreH1 : ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root)) (PreH8 : (root <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root hi child)) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root hi root)) (PreH15 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full gain n ((@replace_Znth Int) (root) ((Znth child gains_now (0 : Int))) (gains_now)))
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))
|--
  “ ((Znth root requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root) ” &&
  “ (root <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root hi child) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((gain + (child * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i gain child (0 : Int) n ((@replace_Znth Int) (root) ((Znth child gains_now (0 : Int))) (gains_now)))
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root requirements_now (0 : Int))) (((@replace_Znth Int) (root) ((Znth child requirements_now (0 : Int))) (requirements_now)))))

noncomputable def sift_caves_partial_solve_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (req : Int) (gain : Int) (root : Int) (hi : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root_2 : Int) (child : Int) ,
forall (PreH1 : ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements_now)) = n)) (PreH5 : (((@Zlength Int) (gains_now)) = n)) (PreH6 : ((0 : Int) <= root)) (PreH7 : (root <= root_2)) (PreH8 : (root_2 <= hi)) (PreH9 : (hi < n)) (PreH10 : ((0 : Int) <= child)) (PreH11 : (child <= hi)) (PreH12 : (SelectedLargerChild requirements_now root_2 hi child)) (PreH13 : ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int)))) (PreH14 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH15 : (HeapOrderedExceptAtFrom requirements_now root hi root_2)) (PreH16 : (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements)))) (PreH17 : (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains)))) ,
  (int64Array.full gain n ((@replace_Znth Int) (root_2) ((Znth child gains_now (0 : Int))) (gains_now)))
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))
|--
  “ ((Znth root_2 requirements_now (0 : Int)) < (Znth child requirements_now (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= root_2) ” &&
  “ (root_2 <= hi) ” &&
  “ (hi < n) ” &&
  “ ((0 : Int) <= child) ” &&
  “ (child <= hi) ” &&
  “ (SelectedLargerChild requirements_now root_2 hi child) ” &&
  “ ((Znth child requirements_now (0 : Int)) <= (Znth (Z.quot (root_2 - 1) 2) requirements_now (0 : Int))) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root hi root_2) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (requirements_now)) = ((@sublist Int) ((hi + 1)) (n) (requirements))) ” &&
  “ (((@sublist Int) ((hi + 1)) (n) (gains_now)) = ((@sublist Int) ((hi + 1)) (n) (gains))) ”
  &&  (((gain + (child * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i gain child (0 : Int) n ((@replace_Znth Int) (root_2) ((Znth child gains_now (0 : Int))) (gains_now)))
  ** (int64Array.full req n ((@replace_Znth Int) (child) ((Znth root_2 requirements_now (0 : Int))) (((@replace_Znth Int) (root_2) ((Znth child requirements_now (0 : Int))) (requirements_now)))))

noncomputable def sort_caves_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full req n requirements)
  ** (int64Array.full gain n gains)
|--
  “ (((Z.quot n 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot n 2) - 1)) ”
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full req n requirements)
  ** (int64Array.full gain n gains)
|--
  “ (((Z.quot n 2) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Z.quot n 2) - 1)) ”
)

noncomputable def sort_caves_safety_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full req n requirements)
  ** (int64Array.full gain n gains)
|--
  “ (((Z.quot n 2) - 1) <= INT_MAX) ”

noncomputable def sort_caves_safety_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full req n requirements)
  ** (int64Array.full gain n gains)
|--
  “ ((INT_MIN) <= ((Z.quot n 2) - 1)) ”

noncomputable def sort_caves_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full req n requirements)
  ** (int64Array.full gain n gains)
|--
  “ ((n ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def sort_caves_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full req n requirements)
  ** (int64Array.full gain n gains)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def sort_caves_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  ((( &( "root" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full req n requirements)
  ** (int64Array.full gain n gains)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_caves_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((-1) <= root)) (PreH8 : (root <= ((Z.quot n 2) - 1))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH10 : (HeapParentsFrom requirements_now (root + 1) (n - 1))) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_caves_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= ((Z.quot n 2) - 1))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH10 : (HeapOrderedExceptAtFrom requirements_now root (n - 1) root)) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def sort_caves_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= ((Z.quot n 2) - 1))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH10 : (HeapOrderedExceptAtFrom requirements_now root (n - 1) root)) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_caves_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after)) (PreH4 : (HeapParentsFrom requirements_after root (n - 1))) (PreH5 : (((@sublist Int) (((n - 1) + 1)) (n) (requirements_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (requirements_now)))) (PreH6 : (((@sublist Int) (((n - 1) + 1)) (n) (gains_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Int) (requirements)) = n)) (PreH10 : (((@Zlength Int) (gains)) = n)) (PreH11 : (((@Zlength Int) (requirements_now)) = n)) (PreH12 : (((@Zlength Int) (gains_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= ((Z.quot n 2) - 1))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH16 : (HeapOrderedExceptAtFrom requirements_now root (n - 1) root)) ,
  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "root" ) )) # Int |-> (root))
|--
  “ ((root - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (root - 1)) ”

noncomputable def sort_caves_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after)) (PreH4 : (HeapParentsFrom requirements_after root (n - 1))) (PreH5 : (((@sublist Int) (((n - 1) + 1)) (n) (requirements_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (requirements_now)))) (PreH6 : (((@sublist Int) (((n - 1) + 1)) (n) (gains_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Int) (requirements)) = n)) (PreH10 : (((@Zlength Int) (gains)) = n)) (PreH11 : (((@Zlength Int) (requirements_now)) = n)) (PreH12 : (((@Zlength Int) (gains_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= ((Z.quot n 2) - 1))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH16 : (HeapOrderedExceptAtFrom requirements_now root (n - 1) root)) ,
  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "root" ) )) # Int |-> (root))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_caves_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (root < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((Z.quot n 2) - 1))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH11 : (HeapParentsFrom requirements_now (root + 1) (n - 1))) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def sort_caves_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (root < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((Z.quot n 2) - 1))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH11 : (HeapParentsFrom requirements_now (root + 1) (n - 1))) ,
  ((( &( "hi" ) )) # Int |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_caves_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= hi)) (PreH8 : (hi <= (n - 1))) (PreH9 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_caves_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  ((( &( "t" ) )) # Int64 |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_caves_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (int64Array.full req n requirements_now)
  ** ((( &( "t" ) )) # Int64 |-> ((Znth (0 : Int) requirements_now (0 : Int))))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (int64Array.full gain n gains_now)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_caves_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (int64Array.full req n ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))
  ** ((( &( "t" ) )) # Int64 |-> ((Znth (0 : Int) requirements_now (0 : Int))))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (int64Array.full gain n gains_now)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_caves_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (int64Array.full gain n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))
  ** ((( &( "t" ) )) # Int64 |-> ((Znth (0 : Int) gains_now (0 : Int))))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_caves_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : (1 <= hi)) (PreH8 : (hi <= (n - 1))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH10 : (HeapOrderedExceptAtFrom requirements_now (0 : Int) (hi - 1) (0 : Int))) (PreH11 : (increasing ((@sublist Int) (hi) (n) (requirements_now)))) (PreH12 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p requirements_now (0 : Int)) <= (Znth q requirements_now (0 : Int))))) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
  ** ((( &( "t" ) )) # Int64 |->_)
|--
  “ ((hi - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (hi - 1)) ”

noncomputable def sort_caves_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : (1 <= hi)) (PreH8 : (hi <= (n - 1))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH10 : (HeapOrderedExceptAtFrom requirements_now (0 : Int) (hi - 1) (0 : Int))) (PreH11 : (increasing ((@sublist Int) (hi) (n) (requirements_now)))) (PreH12 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p requirements_now (0 : Int)) <= (Znth q requirements_now (0 : Int))))) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
  ** ((( &( "t" ) )) # Int64 |->_)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sort_caves_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : (1 <= hi)) (PreH8 : (hi <= (n - 1))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH10 : (HeapOrderedExceptAtFrom requirements_now (0 : Int) (hi - 1) (0 : Int))) (PreH11 : (increasing ((@sublist Int) (hi) (n) (requirements_now)))) (PreH12 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p requirements_now (0 : Int)) <= (Znth q requirements_now (0 : Int))))) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "hi" ) )) # Int |-> (hi))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
  ** ((( &( "t" ) )) # Int64 |->_)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_caves_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after)) (PreH4 : (HeapParentsFrom requirements_after (0 : Int) (hi - 1))) (PreH5 : (((@sublist Int) (((hi - 1) + 1)) (n) (requirements_after)) = ((@sublist Int) (((hi - 1) + 1)) (n) (requirements_now)))) (PreH6 : (((@sublist Int) (((hi - 1) + 1)) (n) (gains_after)) = ((@sublist Int) (((hi - 1) + 1)) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Int) (requirements)) = n)) (PreH10 : (((@Zlength Int) (gains)) = n)) (PreH11 : (((@Zlength Int) (requirements_now)) = n)) (PreH12 : (((@Zlength Int) (gains_now)) = n)) (PreH13 : (1 <= hi)) (PreH14 : (hi <= (n - 1))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH16 : (HeapOrderedExceptAtFrom requirements_now (0 : Int) (hi - 1) (0 : Int))) (PreH17 : (increasing ((@sublist Int) (hi) (n) (requirements_now)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p requirements_now (0 : Int)) <= (Znth q requirements_now (0 : Int))))) ,
  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ ((hi - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (hi - 1)) ”

noncomputable def sort_caves_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after)) (PreH4 : (HeapParentsFrom requirements_after (0 : Int) (hi - 1))) (PreH5 : (((@sublist Int) (((hi - 1) + 1)) (n) (requirements_after)) = ((@sublist Int) (((hi - 1) + 1)) (n) (requirements_now)))) (PreH6 : (((@sublist Int) (((hi - 1) + 1)) (n) (gains_after)) = ((@sublist Int) (((hi - 1) + 1)) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Int) (requirements)) = n)) (PreH10 : (((@Zlength Int) (gains)) = n)) (PreH11 : (((@Zlength Int) (requirements_now)) = n)) (PreH12 : (((@Zlength Int) (gains_now)) = n)) (PreH13 : (1 <= hi)) (PreH14 : (hi <= (n - 1))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH16 : (HeapOrderedExceptAtFrom requirements_now (0 : Int) (hi - 1) (0 : Int))) (PreH17 : (increasing ((@sublist Int) (hi) (n) (requirements_now)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p requirements_now (0 : Int)) <= (Znth q requirements_now (0 : Int))))) ,
  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "hi" ) )) # Int |-> (hi))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sort_caves_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  (int64Array.full req n requirements)
  ** (int64Array.full gain n gains)
|--
  EX requirements_now : (List Int), EX gains_now : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((-1) <= ((Z.quot n 2) - 1)) ” &&
  “ (((Z.quot n 2) - 1) <= ((Z.quot n 2) - 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapParentsFrom requirements_now (((Z.quot n 2) - 1) + 1) (n - 1)) ”
  &&  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  TT && emp 
|--
  “ (HeapParentsFrom requirements (((Z.quot n 2) - 1) + 1) (n - 1)) ” &&
  “ (ParallelPermutation requirements gains requirements gains) ” &&
  “ ((-1) <= ((Z.quot n 2) - 1)) ”
  &&  emp
)

noncomputable def sort_caves_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  (HeapParentsFrom requirements (((Z.quot n 2) - 1) + 1) (n - 1))

noncomputable def sort_caves_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  (ParallelPermutation requirements gains requirements gains)

noncomputable def sort_caves_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) ,
  ((-1) <= ((Z.quot n 2) - 1))

noncomputable def sort_caves_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (root >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((Z.quot n 2) - 1))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH11 : (HeapParentsFrom requirements_now (root + 1) (n - 1))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= ((Z.quot n 2) - 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 root (n - 1) root) ”
  &&  (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (root >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((Z.quot n 2) - 1))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH11 : (HeapParentsFrom requirements_now (root + 1) (n - 1))) ,
  TT && emp 
|--
  “ (HeapOrderedExceptAtFrom requirements_now root (n - 1) root) ”
  &&  emp
)

noncomputable def sort_caves_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (root >= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((Z.quot n 2) - 1))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH11 : (HeapParentsFrom requirements_now (root + 1) (n - 1))) ,
  (HeapOrderedExceptAtFrom requirements_now root (n - 1) root)

noncomputable def sort_caves_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after)) (PreH4 : (HeapParentsFrom requirements_after root (n - 1))) (PreH5 : (((@sublist Int) (((n - 1) + 1)) (n) (requirements_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (requirements_now)))) (PreH6 : (((@sublist Int) (((n - 1) + 1)) (n) (gains_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Int) (requirements)) = n)) (PreH10 : (((@Zlength Int) (gains)) = n)) (PreH11 : (((@Zlength Int) (requirements_now)) = n)) (PreH12 : (((@Zlength Int) (gains_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= ((Z.quot n 2) - 1))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH16 : (HeapOrderedExceptAtFrom requirements_now root (n - 1) root)) ,
  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
|--
  EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((-1) <= (root - 1)) ” &&
  “ ((root - 1) <= ((Z.quot n 2) - 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapParentsFrom requirements_now_2 ((root - 1) + 1) (n - 1)) ”
  &&  (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after)) (PreH4 : (HeapParentsFrom requirements_after root (n - 1))) (PreH5 : (((@sublist Int) (((n - 1) + 1)) (n) (requirements_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (requirements_now)))) (PreH6 : (((@sublist Int) (((n - 1) + 1)) (n) (gains_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Int) (requirements)) = n)) (PreH10 : (((@Zlength Int) (gains)) = n)) (PreH11 : (((@Zlength Int) (requirements_now)) = n)) (PreH12 : (((@Zlength Int) (gains_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= ((Z.quot n 2) - 1))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH16 : (HeapOrderedExceptAtFrom requirements_now root (n - 1) root)) ,
  TT && emp 
|--
  “ (HeapParentsFrom requirements_after ((root - 1) + 1) (n - 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_after gains_after) ”
  &&  emp
)

noncomputable def sort_caves_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after)) (PreH4 : (HeapParentsFrom requirements_after root (n - 1))) (PreH5 : (((@sublist Int) (((n - 1) + 1)) (n) (requirements_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (requirements_now)))) (PreH6 : (((@sublist Int) (((n - 1) + 1)) (n) (gains_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Int) (requirements)) = n)) (PreH10 : (((@Zlength Int) (gains)) = n)) (PreH11 : (((@Zlength Int) (requirements_now)) = n)) (PreH12 : (((@Zlength Int) (gains_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= ((Z.quot n 2) - 1))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH16 : (HeapOrderedExceptAtFrom requirements_now root (n - 1) root)) ,
  (HeapParentsFrom requirements_after ((root - 1) + 1) (n - 1))

noncomputable def sort_caves_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after)) (PreH4 : (HeapParentsFrom requirements_after root (n - 1))) (PreH5 : (((@sublist Int) (((n - 1) + 1)) (n) (requirements_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (requirements_now)))) (PreH6 : (((@sublist Int) (((n - 1) + 1)) (n) (gains_after)) = ((@sublist Int) (((n - 1) + 1)) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Int) (requirements)) = n)) (PreH10 : (((@Zlength Int) (gains)) = n)) (PreH11 : (((@Zlength Int) (requirements_now)) = n)) (PreH12 : (((@Zlength Int) (gains_now)) = n)) (PreH13 : ((0 : Int) <= root)) (PreH14 : (root <= ((Z.quot n 2) - 1))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH16 : (HeapOrderedExceptAtFrom requirements_now root (n - 1) root)) ,
  (ParallelPermutation requirements gains requirements_after gains_after)

noncomputable def sort_caves_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (root < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((Z.quot n 2) - 1))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH11 : (HeapParentsFrom requirements_now (root + 1) (n - 1))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) <= (n - 1)) ” &&
  “ (HeapSortState requirements gains requirements_now_2 gains_now_2 (n - 1)) ”
  &&  (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (root < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((Z.quot n 2) - 1))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH11 : (HeapParentsFrom requirements_now (root + 1) (n - 1))) ,
  TT && emp 
|--
  “ (HeapSortState requirements gains requirements_now gains_now (n - 1)) ”
  &&  emp
)

noncomputable def sort_caves_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (root < (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((-1) <= root)) (PreH9 : (root <= ((Z.quot n 2) - 1))) (PreH10 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH11 : (HeapParentsFrom requirements_now (root + 1) (n - 1))) ,
  (HeapSortState requirements gains requirements_now gains_now (n - 1))

noncomputable def sort_caves_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (int64Array.full gain n ((@replace_Znth Int) (hi) ((Znth (0 : Int) gains_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi gains_now (0 : Int))) (gains_now)))))
  ** (int64Array.full req n ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))
  ** ((( &( "t" ) )) # Int64 |-> ((Znth (0 : Int) gains_now (0 : Int))))
|--
  EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ (1 <= hi) ” &&
  “ (hi <= (n - 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now_2 gains_now_2) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now_2 (0 : Int) (hi - 1) (0 : Int)) ” &&
  “ (increasing ((@sublist Int) (hi) (n) (requirements_now_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p requirements_now_2 (0 : Int)) <= (Znth q requirements_now_2 (0 : Int)))) ”
  &&  (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2)
  ** ((( &( "t" ) )) # Int64 |->_)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  TT && emp 
|--
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))) (0 : Int)) <= (Znth q ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))) (0 : Int)))) ” &&
  “ (increasing ((@sublist Int) (hi) (n) (((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now))))))) ” &&
  “ (HeapOrderedExceptAtFrom ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))) (0 : Int) (hi - 1) (0 : Int)) ” &&
  “ (ParallelPermutation requirements gains ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))) ((@replace_Znth Int) (hi) ((Znth (0 : Int) gains_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi gains_now (0 : Int))) (gains_now))))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (hi) ((Znth (0 : Int) gains_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi gains_now (0 : Int))) (gains_now)))))) = n) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))) = n) ”
  &&  emp
)

noncomputable def sort_caves_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))) (0 : Int)) <= (Znth q ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))) (0 : Int))))

noncomputable def sort_caves_entail_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (increasing ((@sublist Int) (hi) (n) (((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))))

noncomputable def sort_caves_entail_wit_5_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (HeapOrderedExceptAtFrom ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))) (0 : Int) (hi - 1) (0 : Int))

noncomputable def sort_caves_entail_wit_5_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (ParallelPermutation requirements gains ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))) ((@replace_Znth Int) (hi) ((Znth (0 : Int) gains_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi gains_now (0 : Int))) (gains_now)))))

noncomputable def sort_caves_entail_wit_5_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (((@Zlength Int) (((@replace_Znth Int) (hi) ((Znth (0 : Int) gains_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi gains_now (0 : Int))) (gains_now)))))) = n)

noncomputable def sort_caves_entail_wit_5_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (((@Zlength Int) (((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))) = n)

noncomputable def sort_caves_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after)) (PreH4 : (HeapParentsFrom requirements_after (0 : Int) (hi - 1))) (PreH5 : (((@sublist Int) (((hi - 1) + 1)) (n) (requirements_after)) = ((@sublist Int) (((hi - 1) + 1)) (n) (requirements_now)))) (PreH6 : (((@sublist Int) (((hi - 1) + 1)) (n) (gains_after)) = ((@sublist Int) (((hi - 1) + 1)) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Int) (requirements)) = n)) (PreH10 : (((@Zlength Int) (gains)) = n)) (PreH11 : (((@Zlength Int) (requirements_now)) = n)) (PreH12 : (((@Zlength Int) (gains_now)) = n)) (PreH13 : (1 <= hi)) (PreH14 : (hi <= (n - 1))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH16 : (HeapOrderedExceptAtFrom requirements_now (0 : Int) (hi - 1) (0 : Int))) (PreH17 : (increasing ((@sublist Int) (hi) (n) (requirements_now)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p requirements_now (0 : Int)) <= (Znth q requirements_now (0 : Int))))) ,
  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
|--
  EX requirements_now_2 : (List Int), EX gains_now_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now_2)) = n) ” &&
  “ (((@Zlength Int) (gains_now_2)) = n) ” &&
  “ ((0 : Int) <= (hi - 1)) ” &&
  “ ((hi - 1) <= (n - 1)) ” &&
  “ (HeapSortState requirements gains requirements_now_2 gains_now_2 (hi - 1)) ”
  &&  (int64Array.full req n requirements_now_2)
  ** (int64Array.full gain n gains_now_2)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after)) (PreH4 : (HeapParentsFrom requirements_after (0 : Int) (hi - 1))) (PreH5 : (((@sublist Int) (((hi - 1) + 1)) (n) (requirements_after)) = ((@sublist Int) (((hi - 1) + 1)) (n) (requirements_now)))) (PreH6 : (((@sublist Int) (((hi - 1) + 1)) (n) (gains_after)) = ((@sublist Int) (((hi - 1) + 1)) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Int) (requirements)) = n)) (PreH10 : (((@Zlength Int) (gains)) = n)) (PreH11 : (((@Zlength Int) (requirements_now)) = n)) (PreH12 : (((@Zlength Int) (gains_now)) = n)) (PreH13 : (1 <= hi)) (PreH14 : (hi <= (n - 1))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH16 : (HeapOrderedExceptAtFrom requirements_now (0 : Int) (hi - 1) (0 : Int))) (PreH17 : (increasing ((@sublist Int) (hi) (n) (requirements_now)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p requirements_now (0 : Int)) <= (Znth q requirements_now (0 : Int))))) ,
  TT && emp 
|--
  “ (HeapSortState requirements gains requirements_after gains_after (hi - 1)) ”
  &&  emp
)

noncomputable def sort_caves_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements_now gains_now requirements_after gains_after)) (PreH4 : (HeapParentsFrom requirements_after (0 : Int) (hi - 1))) (PreH5 : (((@sublist Int) (((hi - 1) + 1)) (n) (requirements_after)) = ((@sublist Int) (((hi - 1) + 1)) (n) (requirements_now)))) (PreH6 : (((@sublist Int) (((hi - 1) + 1)) (n) (gains_after)) = ((@sublist Int) (((hi - 1) + 1)) (n) (gains_now)))) (PreH7 : (1 <= n)) (PreH8 : (n <= 100000)) (PreH9 : (((@Zlength Int) (requirements)) = n)) (PreH10 : (((@Zlength Int) (gains)) = n)) (PreH11 : (((@Zlength Int) (requirements_now)) = n)) (PreH12 : (((@Zlength Int) (gains_now)) = n)) (PreH13 : (1 <= hi)) (PreH14 : (hi <= (n - 1))) (PreH15 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH16 : (HeapOrderedExceptAtFrom requirements_now (0 : Int) (hi - 1) (0 : Int))) (PreH17 : (increasing ((@sublist Int) (hi) (n) (requirements_now)))) (PreH18 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p requirements_now (0 : Int)) <= (Znth q requirements_now (0 : Int))))) ,
  (HeapSortState requirements gains requirements_after gains_after (hi - 1))

noncomputable def sort_caves_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  EX requirements_after : (List Int), EX gains_after : (List Int),
  “ (((@Zlength Int) (requirements_after)) = n) ” &&
  “ (((@Zlength Int) (gains_after)) = n) ” &&
  “ (ParallelPermutation requirements gains requirements_after gains_after) ” &&
  “ (increasing requirements_after) ”
  &&  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  TT && emp 
|--
  “ (increasing requirements_now) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ”
  &&  emp
)

noncomputable def sort_caves_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (increasing requirements_now)

noncomputable def sort_caves_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi <= (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (ParallelPermutation requirements gains requirements_now gains_now)

noncomputable def sort_caves_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= ((Z.quot n 2) - 1))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH10 : (HeapOrderedExceptAtFrom requirements_now root (n - 1) root)) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (root <= (n - 1)) ”
) ∨
(
forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (root <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (requirements)) = n)) (PreH8 : (((@Zlength Int) (gains)) = n)) (PreH9 : (((@Zlength Int) (requirements_now)) = n)) (PreH10 : (((@Zlength Int) (gains_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= ((Z.quot n 2) - 1))) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root (n - 1) root)) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (root <= (n - 1)) ”
)

noncomputable def sort_caves_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (root <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (root >= INT_MIN)) (PreH4 : (n >= INT_MIN)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (((@Zlength Int) (requirements)) = n)) (PreH8 : (((@Zlength Int) (gains)) = n)) (PreH9 : (((@Zlength Int) (requirements_now)) = n)) (PreH10 : (((@Zlength Int) (gains_now)) = n)) (PreH11 : ((0 : Int) <= root)) (PreH12 : (root <= ((Z.quot n 2) - 1))) (PreH13 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH14 : (HeapOrderedExceptAtFrom requirements_now root (n - 1) root)) ,
  ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "root" ) )) # Int |-> (root))
  ** (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (root <= (n - 1)) ”

noncomputable def sort_caves_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (root : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : ((0 : Int) <= root)) (PreH8 : (root <= ((Z.quot n 2) - 1))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH10 : (HeapOrderedExceptAtFrom requirements_now root (n - 1) root)) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root (n - 1) root) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= root) ” &&
  “ (root <= ((Z.quot n 2) - 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now root (n - 1) root) ”
  &&  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sort_caves_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  sort_caves_partial_solve_wit_1_pure (programVariables := programVariables) -> sort_caves_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def sort_caves_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (hi > (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi <= (n - 1)) ” &&
  “ (HeapSortState requirements gains requirements_now gains_now hi) ”
  &&  (((req + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) requirements_now (0 : Int))))
  ** (int64Array.missing_i req (0 : Int) (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sort_caves_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (hi > (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi <= (n - 1)) ” &&
  “ (HeapSortState requirements gains requirements_now gains_now hi) ”
  &&  (((req + (hi * sizeof(INT64)))) # Int64 |-> ((Znth hi requirements_now (0 : Int))))
  ** (int64Array.missing_i req hi (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sort_caves_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (hi > (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi <= (n - 1)) ” &&
  “ (HeapSortState requirements gains requirements_now gains_now hi) ”
  &&  (((req + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i req (0 : Int) (0 : Int) n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def sort_caves_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (int64Array.full req n ((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))
  ** (int64Array.full gain n gains_now)
|--
  “ (hi > (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi <= (n - 1)) ” &&
  “ (HeapSortState requirements gains requirements_now gains_now hi) ”
  &&  (((req + (hi * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i req hi (0 : Int) n ((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))
  ** (int64Array.full gain n gains_now)

noncomputable def sort_caves_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (int64Array.full req n ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))
  ** (int64Array.full gain n gains_now)
|--
  “ (hi > (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi <= (n - 1)) ” &&
  “ (HeapSortState requirements gains requirements_now gains_now hi) ”
  &&  (((gain + ((0 : Int) * sizeof(INT64)))) # Int64 |-> ((Znth (0 : Int) gains_now (0 : Int))))
  ** (int64Array.missing_i gain (0 : Int) (0 : Int) n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))

noncomputable def sort_caves_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (int64Array.full gain n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))
|--
  “ (hi > (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi <= (n - 1)) ” &&
  “ (HeapSortState requirements gains requirements_now gains_now hi) ”
  &&  (((gain + (hi * sizeof(INT64)))) # Int64 |-> ((Znth hi gains_now (0 : Int))))
  ** (int64Array.missing_i gain hi (0 : Int) n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))

noncomputable def sort_caves_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (int64Array.full gain n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))
|--
  “ (hi > (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi <= (n - 1)) ” &&
  “ (HeapSortState requirements gains requirements_now gains_now hi) ”
  &&  (((gain + ((0 : Int) * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i gain (0 : Int) (0 : Int) n gains_now)
  ** (int64Array.full req n ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))

noncomputable def sort_caves_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (hi > (0 : Int))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (((@Zlength Int) (requirements)) = n)) (PreH5 : (((@Zlength Int) (gains)) = n)) (PreH6 : (((@Zlength Int) (requirements_now)) = n)) (PreH7 : (((@Zlength Int) (gains_now)) = n)) (PreH8 : ((0 : Int) <= hi)) (PreH9 : (hi <= (n - 1))) (PreH10 : (HeapSortState requirements gains requirements_now gains_now hi)) ,
  (int64Array.full gain n ((@replace_Znth Int) ((0 : Int)) ((Znth hi gains_now (0 : Int))) (gains_now)))
  ** (int64Array.full req n ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))
|--
  “ (hi > (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= hi) ” &&
  “ (hi <= (n - 1)) ” &&
  “ (HeapSortState requirements gains requirements_now gains_now hi) ”
  &&  (((gain + (hi * sizeof(INT64)))) # Int64 |->_)
  ** (int64Array.missing_i gain hi (0 : Int) n ((@replace_Znth Int) ((0 : Int)) ((Znth hi gains_now (0 : Int))) (gains_now)))
  ** (int64Array.full req n ((@replace_Znth Int) (hi) ((Znth (0 : Int) requirements_now (0 : Int))) (((@replace_Znth Int) ((0 : Int)) ((Znth hi requirements_now (0 : Int))) (requirements_now)))))

noncomputable def sort_caves_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_now : (List Int)) (gains_now : (List Int)) (hi : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (((@Zlength Int) (requirements)) = n)) (PreH4 : (((@Zlength Int) (gains)) = n)) (PreH5 : (((@Zlength Int) (requirements_now)) = n)) (PreH6 : (((@Zlength Int) (gains_now)) = n)) (PreH7 : (1 <= hi)) (PreH8 : (hi <= (n - 1))) (PreH9 : (ParallelPermutation requirements gains requirements_now gains_now)) (PreH10 : (HeapOrderedExceptAtFrom requirements_now (0 : Int) (hi - 1) (0 : Int))) (PreH11 : (increasing ((@sublist Int) (hi) (n) (requirements_now)))) (PreH12 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p requirements_now (0 : Int)) <= (Znth q requirements_now (0 : Int))))) ,
  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (hi - 1)) ” &&
  “ ((hi - 1) < n) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now (0 : Int) (hi - 1) (0 : Int)) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (((@Zlength Int) (requirements_now)) = n) ” &&
  “ (((@Zlength Int) (gains_now)) = n) ” &&
  “ (1 <= hi) ” &&
  “ (hi <= (n - 1)) ” &&
  “ (ParallelPermutation requirements gains requirements_now gains_now) ” &&
  “ (HeapOrderedExceptAtFrom requirements_now (0 : Int) (hi - 1) (0 : Int)) ” &&
  “ (increasing ((@sublist Int) (hi) (n) (requirements_now))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < hi)) ∧ (hi <= q)) ∧ (q < n)) -> ((Znth p requirements_now (0 : Int)) <= (Znth q requirements_now (0 : Int)))) ”
  &&  (int64Array.full req n requirements_now)
  ** (int64Array.full gain n gains_now)

noncomputable def solver_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after)) (PreH4 : (increasing requirements_after)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) < ((@Zlength Int) ((Znth i caves __default)))) ∧ (((@Zlength Int) ((Znth i caves __default))) <= 100000)))) (PreH8 : (((@Zlength Int) ((List.flatten (caves)))) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) ((List.flatten (caves)))))) -> ((1 <= (Znth k (List.flatten (caves)) (0 : Int))) ∧ ((Znth k (List.flatten (caves)) (0 : Int)) <= 1000000000)))) (PreH10 : (n = ((@Zlength (List Int)) (caves)))) (PreH11 : (((@Zlength Int) (requirements)) = n)) (PreH12 : (((@Zlength Int) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains)) ,
  ((( &( "gained" ) )) # Int64 |->_)
  ** ((( &( "need" ) )) # Int64 |-> ((0 : Int)))
  ** (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after)) (PreH4 : (increasing requirements_after)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) < ((@Zlength Int) ((Znth i caves __default)))) ∧ (((@Zlength Int) ((Znth i caves __default))) <= 100000)))) (PreH8 : (((@Zlength Int) ((List.flatten (caves)))) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) ((List.flatten (caves)))))) -> ((1 <= (Znth k (List.flatten (caves)) (0 : Int))) ∧ ((Znth k (List.flatten (caves)) (0 : Int)) <= 1000000000)))) (PreH10 : (n = ((@Zlength (List Int)) (caves)))) (PreH11 : (((@Zlength Int) (requirements)) = n)) (PreH12 : (((@Zlength Int) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains)) ,
  ((( &( "need" ) )) # Int64 |->_)
  ** (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after)) (PreH4 : (increasing requirements_after)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) < ((@Zlength Int) ((Znth i caves __default)))) ∧ (((@Zlength Int) ((Znth i caves __default))) <= 100000)))) (PreH8 : (((@Zlength Int) ((List.flatten (caves)))) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) ((List.flatten (caves)))))) -> ((1 <= (Znth k (List.flatten (caves)) (0 : Int))) ∧ ((Znth k (List.flatten (caves)) (0 : Int)) <= 1000000000)))) (PreH10 : (n = ((@Zlength (List Int)) (caves)))) (PreH11 : (((@Zlength Int) (requirements)) = n)) (PreH12 : (((@Zlength Int) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "gained" ) )) # Int64 |-> ((0 : Int)))
  ** ((( &( "need" ) )) # Int64 |-> ((0 : Int)))
  ** (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def solver_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (List Int)) (caves)))) (PreH5 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Int) (gains_sorted)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : ((0 : Int) <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves)) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (need))
  ** (int64Array.full gain n gains_sorted)
|--
  “ (((Znth i requirements_sorted (0 : Int)) - gained) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i requirements_sorted (0 : Int)) - gained)) ”
) ∨
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (List Int)) (caves)))) (PreH5 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Int) (gains_sorted)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : ((0 : Int) <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves)) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (need))
  ** (int64Array.full gain n gains_sorted)
|--
  “ (((Znth i requirements_sorted (0 : Int)) - gained) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= ((Znth i requirements_sorted (0 : Int)) - gained)) ”
)

noncomputable def solver_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (List Int)) (caves)))) (PreH5 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Int) (gains_sorted)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : ((0 : Int) <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves)) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (need))
  ** (int64Array.full gain n gains_sorted)
|--
  “ (((Znth i requirements_sorted (0 : Int)) - gained) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (List Int)) (caves)))) (PreH5 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Int) (gains_sorted)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : ((0 : Int) <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves)) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |->_)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (need))
  ** (int64Array.full gain n gains_sorted)
|--
  “ ((-9223372036854775808) <= ((Znth i requirements_sorted (0 : Int)) - gained)) ”

noncomputable def solver_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full gain n gains_sorted)
  ** (int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
|--
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (gained + (Znth i gains_sorted (0 : Int)))) ”
) ∨
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full gain n gains_sorted)
  ** (int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
|--
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (gained + (Znth i gains_sorted (0 : Int)))) ”
)

noncomputable def solver_safety_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full gain n gains_sorted)
  ** (int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
|--
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_5_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full gain n gains_sorted)
  ** (int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
|--
  “ ((-9223372036854775808) <= (gained + (Znth i gains_sorted (0 : Int)))) ”

noncomputable def solver_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full gain n gains_sorted)
  ** (int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (need))
|--
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (gained + (Znth i gains_sorted (0 : Int)))) ”
) ∨
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full gain n gains_sorted)
  ** (int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (need))
|--
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (gained + (Znth i gains_sorted (0 : Int)))) ”
)

noncomputable def solver_safety_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full gain n gains_sorted)
  ** (int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (need))
|--
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 9223372036854775807) ”

noncomputable def solver_safety_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full gain n gains_sorted)
  ** (int64Array.full req n requirements_sorted)
  ** ((( &( "start" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> (gained))
  ** ((( &( "need" ) )) # Int64 |-> (need))
|--
  “ ((-9223372036854775808) <= (gained + (Znth i gains_sorted (0 : Int)))) ”

noncomputable def solver_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full gain n gains_sorted)
  ** (int64Array.full req n requirements_sorted)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> ((gained + (Znth i gains_sorted (0 : Int)))))
  ** ((( &( "need" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full gain n gains_sorted)
  ** (int64Array.full req n requirements_sorted)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> ((gained + (Znth i gains_sorted (0 : Int)))))
  ** ((( &( "need" ) )) # Int64 |-> (((Znth i requirements_sorted (0 : Int)) - gained)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full gain n gains_sorted)
  ** (int64Array.full req n requirements_sorted)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> ((gained + (Znth i gains_sorted (0 : Int)))))
  ** ((( &( "need" ) )) # Int64 |-> (need))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def solver_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full gain n gains_sorted)
  ** (int64Array.full req n requirements_sorted)
  ** ((( &( "req" ) )) # Ptr |-> (req))
  ** ((( &( "gain" ) )) # Ptr |-> (gain))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "gained" ) )) # Int64 |-> ((gained + (Znth i gains_sorted (0 : Int)))))
  ** ((( &( "need" ) )) # Int64 |-> (need))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def solver_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after)) (PreH4 : (increasing requirements_after)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) < ((@Zlength Int) ((Znth i caves __default)))) ∧ (((@Zlength Int) ((Znth i caves __default))) <= 100000)))) (PreH8 : (((@Zlength Int) ((List.flatten (caves)))) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) ((List.flatten (caves)))))) -> ((1 <= (Znth k (List.flatten (caves)) (0 : Int))) ∧ ((Znth k (List.flatten (caves)) (0 : Int)) <= 1000000000)))) (PreH10 : (n = ((@Zlength (List Int)) (caves)))) (PreH11 : (((@Zlength Int) (requirements)) = n)) (PreH12 : (((@Zlength Int) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains)) ,
  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
|--
  EX requirements_sorted : (List Int), EX gains_sorted : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength (List Int)) (caves))) ” &&
  “ (((@Zlength Int) (requirements_sorted)) = n) ” &&
  “ (((@Zlength Int) (gains_sorted)) = n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 100000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 1000000001) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (gains_sorted))))) ” &&
  “ (CaveInputBounds caves) ” &&
  “ (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted) ” &&
  “ (CaveSummaryBounds requirements_sorted gains_sorted) ” &&
  “ (GreedyNeed requirements_sorted gains_sorted (0 : Int) (0 : Int)) ”
  &&  (int64Array.full req n requirements_sorted)
  ** (int64Array.full gain n gains_sorted)
) ∨
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after)) (PreH4 : (increasing requirements_after)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) < ((@Zlength Int) ((Znth i caves __default)))) ∧ (((@Zlength Int) ((Znth i caves __default))) <= 100000)))) (PreH8 : (((@Zlength Int) ((List.flatten (caves)))) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) ((List.flatten (caves)))))) -> ((1 <= (Znth k (List.flatten (caves)) (0 : Int))) ∧ ((Znth k (List.flatten (caves)) (0 : Int)) <= 1000000000)))) (PreH10 : (n = ((@Zlength (List Int)) (caves)))) (PreH11 : (((@Zlength Int) (requirements)) = n)) (PreH12 : (((@Zlength Int) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains)) ,
  TT && emp 
|--
  “ (GreedyNeed requirements_after gains_after (0 : Int) (0 : Int)) ” &&
  “ (CaveSummaryBounds requirements_after gains_after) ” &&
  “ (SortedCaveSummaries caves requirements gains requirements_after gains_after) ” &&
  “ (CaveInputBounds caves) ” &&
  “ ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (gains_after))))) ”
  &&  emp
)

noncomputable def solver_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after)) (PreH4 : (increasing requirements_after)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) < ((@Zlength Int) ((Znth i caves __default)))) ∧ (((@Zlength Int) ((Znth i caves __default))) <= 100000)))) (PreH8 : (((@Zlength Int) ((List.flatten (caves)))) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) ((List.flatten (caves)))))) -> ((1 <= (Znth k (List.flatten (caves)) (0 : Int))) ∧ ((Znth k (List.flatten (caves)) (0 : Int)) <= 1000000000)))) (PreH10 : (n = ((@Zlength (List Int)) (caves)))) (PreH11 : (((@Zlength Int) (requirements)) = n)) (PreH12 : (((@Zlength Int) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains)) ,
  (GreedyNeed requirements_after gains_after (0 : Int) (0 : Int))

noncomputable def solver_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after)) (PreH4 : (increasing requirements_after)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) < ((@Zlength Int) ((Znth i caves __default)))) ∧ (((@Zlength Int) ((Znth i caves __default))) <= 100000)))) (PreH8 : (((@Zlength Int) ((List.flatten (caves)))) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) ((List.flatten (caves)))))) -> ((1 <= (Znth k (List.flatten (caves)) (0 : Int))) ∧ ((Znth k (List.flatten (caves)) (0 : Int)) <= 1000000000)))) (PreH10 : (n = ((@Zlength (List Int)) (caves)))) (PreH11 : (((@Zlength Int) (requirements)) = n)) (PreH12 : (((@Zlength Int) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains)) ,
  (CaveSummaryBounds requirements_after gains_after)

noncomputable def solver_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after)) (PreH4 : (increasing requirements_after)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) < ((@Zlength Int) ((Znth i caves __default)))) ∧ (((@Zlength Int) ((Znth i caves __default))) <= 100000)))) (PreH8 : (((@Zlength Int) ((List.flatten (caves)))) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) ((List.flatten (caves)))))) -> ((1 <= (Znth k (List.flatten (caves)) (0 : Int))) ∧ ((Znth k (List.flatten (caves)) (0 : Int)) <= 1000000000)))) (PreH10 : (n = ((@Zlength (List Int)) (caves)))) (PreH11 : (((@Zlength Int) (requirements)) = n)) (PreH12 : (((@Zlength Int) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains)) ,
  (SortedCaveSummaries caves requirements gains requirements_after gains_after)

noncomputable def solver_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after)) (PreH4 : (increasing requirements_after)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) < ((@Zlength Int) ((Znth i caves __default)))) ∧ (((@Zlength Int) ((Znth i caves __default))) <= 100000)))) (PreH8 : (((@Zlength Int) ((List.flatten (caves)))) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) ((List.flatten (caves)))))) -> ((1 <= (Znth k (List.flatten (caves)) (0 : Int))) ∧ ((Znth k (List.flatten (caves)) (0 : Int)) <= 1000000000)))) (PreH10 : (n = ((@Zlength (List Int)) (caves)))) (PreH11 : (((@Zlength Int) (requirements)) = n)) (PreH12 : (((@Zlength Int) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains)) ,
  (CaveInputBounds caves)

noncomputable def solver_entail_wit_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Zlength Int) (requirements_after)) = n)) (PreH2 : (((@Zlength Int) (gains_after)) = n)) (PreH3 : (ParallelPermutation requirements gains requirements_after gains_after)) (PreH4 : (increasing requirements_after)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) < ((@Zlength Int) ((Znth i caves __default)))) ∧ (((@Zlength Int) ((Znth i caves __default))) <= 100000)))) (PreH8 : (((@Zlength Int) ((List.flatten (caves)))) <= 100000)) (PreH9 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) ((List.flatten (caves)))))) -> ((1 <= (Znth k (List.flatten (caves)) (0 : Int))) ∧ ((Znth k (List.flatten (caves)) (0 : Int)) <= 1000000000)))) (PreH10 : (n = ((@Zlength (List Int)) (caves)))) (PreH11 : (((@Zlength Int) (requirements)) = n)) (PreH12 : (((@Zlength Int) (gains)) = n)) (PreH13 : (CaveSummaryBridge caves requirements gains)) ,
  ((0 : Int) = (sum (((@sublist Int) ((0 : Int)) ((0 : Int)) (gains_after)))))

noncomputable def solver_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full gain n gains_sorted)
  ** (int64Array.full req n requirements_sorted)
|--
  EX requirements_sorted_2 : (List Int), EX gains_sorted_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength (List Int)) (caves))) ” &&
  “ (((@Zlength Int) (requirements_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (gains_sorted_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (gained + (Znth i gains_sorted (0 : Int)))) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 100000) ” &&
  “ ((0 : Int) <= ((Znth i requirements_sorted (0 : Int)) - gained)) ” &&
  “ (((Znth i requirements_sorted (0 : Int)) - gained) <= 1000000001) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (gains_sorted_2))))) ” &&
  “ (CaveInputBounds caves) ” &&
  “ (SortedCaveSummaries caves requirements gains requirements_sorted_2 gains_sorted_2) ” &&
  “ (CaveSummaryBounds requirements_sorted_2 gains_sorted_2) ” &&
  “ (GreedyNeed requirements_sorted_2 gains_sorted_2 (i + 1) ((Znth i requirements_sorted (0 : Int)) - gained)) ”
  &&  (int64Array.full req n requirements_sorted_2)
  ** (int64Array.full gain n gains_sorted_2)
) ∨
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  TT && emp 
|--
  “ (GreedyNeed requirements_sorted gains_sorted (i + 1) ((Znth i requirements_sorted (0 : Int)) - gained)) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (gains_sorted))))) ” &&
  “ (((Znth i requirements_sorted (0 : Int)) - gained) <= 1000000001) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 100000) ” &&
  “ ((0 : Int) <= (gained + (Znth i gains_sorted (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (GreedyNeed requirements_sorted gains_sorted (i + 1) ((Znth i requirements_sorted (0 : Int)) - gained))

noncomputable def solver_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  ((gained + (Znth i gains_sorted (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (gains_sorted)))))

noncomputable def solver_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (((Znth i requirements_sorted (0 : Int)) - gained) <= 1000000001)

noncomputable def solver_entail_wit_2_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  ((gained + (Znth i gains_sorted (0 : Int))) <= 100000)

noncomputable def solver_entail_wit_2_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  ((0 : Int) <= (gained + (Znth i gains_sorted (0 : Int))))

noncomputable def solver_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full gain n gains_sorted)
  ** (int64Array.full req n requirements_sorted)
|--
  EX requirements_sorted_2 : (List Int), EX gains_sorted_2 : (List Int),
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength (List Int)) (caves))) ” &&
  “ (((@Zlength Int) (requirements_sorted_2)) = n) ” &&
  “ (((@Zlength Int) (gains_sorted_2)) = n) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= (gained + (Znth i gains_sorted (0 : Int)))) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 100000) ” &&
  “ ((0 : Int) <= need) ” &&
  “ (need <= 1000000001) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (gains_sorted_2))))) ” &&
  “ (CaveInputBounds caves) ” &&
  “ (SortedCaveSummaries caves requirements gains requirements_sorted_2 gains_sorted_2) ” &&
  “ (CaveSummaryBounds requirements_sorted_2 gains_sorted_2) ” &&
  “ (GreedyNeed requirements_sorted_2 gains_sorted_2 (i + 1) need) ”
  &&  (int64Array.full req n requirements_sorted_2)
  ** (int64Array.full gain n gains_sorted_2)
) ∨
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  TT && emp 
|--
  “ (GreedyNeed requirements_sorted gains_sorted (i + 1) need) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (gains_sorted))))) ” &&
  “ ((gained + (Znth i gains_sorted (0 : Int))) <= 100000) ” &&
  “ ((0 : Int) <= (gained + (Znth i gains_sorted (0 : Int)))) ”
  &&  emp
)

noncomputable def solver_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (GreedyNeed requirements_sorted gains_sorted (i + 1) need)

noncomputable def solver_entail_wit_2_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  ((gained + (Znth i gains_sorted (0 : Int))) = (sum (((@sublist Int) ((0 : Int)) ((i + 1)) (gains_sorted)))))

noncomputable def solver_entail_wit_2_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  ((gained + (Znth i gains_sorted (0 : Int))) <= 100000)

noncomputable def solver_entail_wit_2_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  ((0 : Int) <= (gained + (Znth i gains_sorted (0 : Int))))

noncomputable def solver_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (List Int)) (caves)))) (PreH5 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Int) (gains_sorted)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : ((0 : Int) <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves)) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  ((( &( "gained" ) )) # Int64 |-> (gained))
  ** (int64Array.full req n requirements_sorted)
  ** (int64Array.full gain n gains_sorted)
|--
  EX requirements_after : (List Int), EX gains_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib.Spec  caves need) ” &&
  “ (((@Zlength Int) (requirements_after)) = n) ” &&
  “ (((@Zlength Int) (gains_after)) = n) ”
  &&  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
  ** ((( &( "gained" ) )) # Int64 |->_)
) ∨
(
forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (List Int)) (caves)))) (PreH5 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Int) (gains_sorted)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : ((0 : Int) <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves)) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  TT && emp 
|--
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib.Spec  caves need) ”
  &&  emp
)

noncomputable def solver_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (List Int)) (caves)))) (PreH5 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Int) (gains_sorted)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : ((0 : Int) <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves)) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib.Spec  caves need)

noncomputable def solver_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (req : Int) (gain : Int) (n : Int) (need : Int) (requirements_after : (List Int)) (gains_after : (List Int)) ,
forall (PreH1 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib.Spec  caves need)) (PreH2 : (((@Zlength Int) (requirements_after)) = n)) (PreH3 : (((@Zlength Int) (gains_after)) = n)) ,
  (int64Array.full req n requirements_after)
  ** (int64Array.full gain n gains_after)
|--
  EX req_after : (List Int), EX gain_after : (List Int),
  “ ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib.Spec  caves need) ” &&
  “ (((@Zlength Int) (req_after)) = n) ” &&
  “ (((@Zlength Int) (gain_after)) = n) ”
  &&  (int64Array.full req n req_after)
  ** (int64Array.full gain n gain_after)

noncomputable def solver_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) < ((@Zlength Int) ((Znth i caves __default)))) ∧ (((@Zlength Int) ((Znth i caves __default))) <= 100000)))) (PreH4 : (((@Zlength Int) ((List.flatten (caves)))) <= 100000)) (PreH5 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) ((List.flatten (caves)))))) -> ((1 <= (Znth k (List.flatten (caves)) (0 : Int))) ∧ ((Znth k (List.flatten (caves)) (0 : Int)) <= 1000000000)))) (PreH6 : (n = ((@Zlength (List Int)) (caves)))) (PreH7 : (((@Zlength Int) (requirements)) = n)) (PreH8 : (((@Zlength Int) (gains)) = n)) (PreH9 : (CaveSummaryBridge caves requirements gains)) ,
  (int64Array.full req n requirements)
  ** (int64Array.full gain n gains)
|--
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ forall (i : Int), ((((0 : Int) <= i) ∧ (i < n)) -> (((0 : Int) < ((@Zlength Int) ((Znth i caves __default)))) ∧ (((@Zlength Int) ((Znth i caves __default))) <= 100000))) ” &&
  “ (((@Zlength Int) ((List.flatten (caves)))) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < ((@Zlength Int) ((List.flatten (caves)))))) -> ((1 <= (Znth k (List.flatten (caves)) (0 : Int))) ∧ ((Znth k (List.flatten (caves)) (0 : Int)) <= 1000000000))) ” &&
  “ (n = ((@Zlength (List Int)) (caves))) ” &&
  “ (((@Zlength Int) (requirements)) = n) ” &&
  “ (((@Zlength Int) (gains)) = n) ” &&
  “ (CaveSummaryBridge caves requirements gains) ”
  &&  (int64Array.full req n requirements)
  ** (int64Array.full gain n gains)

noncomputable def solver_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength (List Int)) (caves)))) (PreH5 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH6 : (((@Zlength Int) (gains_sorted)) = n)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i <= n)) (PreH9 : ((0 : Int) <= gained)) (PreH10 : (gained <= 100000)) (PreH11 : ((0 : Int) <= need)) (PreH12 : (need <= 1000000001)) (PreH13 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH14 : (CaveInputBounds caves)) (PreH15 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH16 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH17 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full req n requirements_sorted)
  ** (int64Array.full gain n gains_sorted)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength (List Int)) (caves))) ” &&
  “ (((@Zlength Int) (requirements_sorted)) = n) ” &&
  “ (((@Zlength Int) (gains_sorted)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= gained) ” &&
  “ (gained <= 100000) ” &&
  “ ((0 : Int) <= need) ” &&
  “ (need <= 1000000001) ” &&
  “ (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted))))) ” &&
  “ (CaveInputBounds caves) ” &&
  “ (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted) ” &&
  “ (CaveSummaryBounds requirements_sorted gains_sorted) ” &&
  “ (GreedyNeed requirements_sorted gains_sorted i need) ”
  &&  (((req + (i * sizeof(INT64)))) # Int64 |-> ((Znth i requirements_sorted (0 : Int))))
  ** (int64Array.missing_i req i (0 : Int) n requirements_sorted)
  ** (int64Array.full gain n gains_sorted)

noncomputable def solver_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) > need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full req n requirements_sorted)
  ** (int64Array.full gain n gains_sorted)
|--
  “ (((Znth i requirements_sorted (0 : Int)) - gained) > need) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength (List Int)) (caves))) ” &&
  “ (((@Zlength Int) (requirements_sorted)) = n) ” &&
  “ (((@Zlength Int) (gains_sorted)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= gained) ” &&
  “ (gained <= 100000) ” &&
  “ ((0 : Int) <= need) ” &&
  “ (need <= 1000000001) ” &&
  “ (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted))))) ” &&
  “ (CaveInputBounds caves) ” &&
  “ (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted) ” &&
  “ (CaveSummaryBounds requirements_sorted gains_sorted) ” &&
  “ (GreedyNeed requirements_sorted gains_sorted i need) ”
  &&  (((gain + (i * sizeof(INT64)))) # Int64 |-> ((Znth i gains_sorted (0 : Int))))
  ** (int64Array.missing_i gain i (0 : Int) n gains_sorted)
  ** (int64Array.full req n requirements_sorted)

noncomputable def solver_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (caves : (List (List Int))) (requirements : (List Int)) (gains : (List Int)) (req : Int) (gain : Int) (n : Int) (requirements_sorted : (List Int)) (gains_sorted : (List Int)) (i : Int) (gained : Int) (need : Int) ,
forall (PreH1 : (((Znth i requirements_sorted (0 : Int)) - gained) <= need)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength (List Int)) (caves)))) (PreH6 : (((@Zlength Int) (requirements_sorted)) = n)) (PreH7 : (((@Zlength Int) (gains_sorted)) = n)) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i <= n)) (PreH10 : ((0 : Int) <= gained)) (PreH11 : (gained <= 100000)) (PreH12 : ((0 : Int) <= need)) (PreH13 : (need <= 1000000001)) (PreH14 : (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted)))))) (PreH15 : (CaveInputBounds caves)) (PreH16 : (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted)) (PreH17 : (CaveSummaryBounds requirements_sorted gains_sorted)) (PreH18 : (GreedyNeed requirements_sorted gains_sorted i need)) ,
  (int64Array.full req n requirements_sorted)
  ** (int64Array.full gain n gains_sorted)
|--
  “ (((Znth i requirements_sorted (0 : Int)) - gained) <= need) ” &&
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 100000) ” &&
  “ (n = ((@Zlength (List Int)) (caves))) ” &&
  “ (((@Zlength Int) (requirements_sorted)) = n) ” &&
  “ (((@Zlength Int) (gains_sorted)) = n) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= gained) ” &&
  “ (gained <= 100000) ” &&
  “ ((0 : Int) <= need) ” &&
  “ (need <= 1000000001) ” &&
  “ (gained = (sum (((@sublist Int) ((0 : Int)) (i) (gains_sorted))))) ” &&
  “ (CaveInputBounds caves) ” &&
  “ (SortedCaveSummaries caves requirements gains requirements_sorted gains_sorted) ” &&
  “ (CaveSummaryBounds requirements_sorted gains_sorted) ” &&
  “ (GreedyNeed requirements_sorted gains_sorted i need) ”
  &&  (((gain + (i * sizeof(INT64)))) # Int64 |-> ((Znth i gains_sorted (0 : Int))))
  ** (int64Array.missing_i gain i (0 : Int) n gains_sorted)
  ** (int64Array.full req n requirements_sorted)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_sift_caves_safety_wit_1 : sift_caves_safety_wit_1 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_2 : sift_caves_safety_wit_2 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_3 : sift_caves_safety_wit_3 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_4 : sift_caves_safety_wit_4 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_5 : sift_caves_safety_wit_5 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_6 : sift_caves_safety_wit_6 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_7 : sift_caves_safety_wit_7 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_8 : sift_caves_safety_wit_8 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_9 : sift_caves_safety_wit_9 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_10 : sift_caves_safety_wit_10 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_11 : sift_caves_safety_wit_11 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_12 : sift_caves_safety_wit_12 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_13 : sift_caves_safety_wit_13 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_14 : sift_caves_safety_wit_14 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_15 : sift_caves_safety_wit_15 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_16 : sift_caves_safety_wit_16 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_17 : sift_caves_safety_wit_17 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_18 : sift_caves_safety_wit_18 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_19 : sift_caves_safety_wit_19 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_20 : sift_caves_safety_wit_20 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_21 : sift_caves_safety_wit_21 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_22 : sift_caves_safety_wit_22 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_23 : sift_caves_safety_wit_23 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_24 : sift_caves_safety_wit_24 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_25 : sift_caves_safety_wit_25 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_26 : sift_caves_safety_wit_26 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_27 : sift_caves_safety_wit_27 (programVariables := programVariables)
  proof_of_sift_caves_safety_wit_28 : sift_caves_safety_wit_28 (programVariables := programVariables)
  proof_of_sift_caves_entail_wit_4_1 : sift_caves_entail_wit_4_1 (programVariables := programVariables)
  proof_of_sift_caves_entail_wit_4_2 : sift_caves_entail_wit_4_2 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_1 : sift_caves_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_2 : sift_caves_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_3 : sift_caves_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_4 : sift_caves_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_5 : sift_caves_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_6 : sift_caves_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_7 : sift_caves_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_8 : sift_caves_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_9 : sift_caves_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_10 : sift_caves_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_11 : sift_caves_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_12 : sift_caves_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_13 : sift_caves_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_14 : sift_caves_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_15 : sift_caves_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_16 : sift_caves_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_17 : sift_caves_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_18 : sift_caves_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_19 : sift_caves_partial_solve_wit_19 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_20 : sift_caves_partial_solve_wit_20 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_21 : sift_caves_partial_solve_wit_21 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_22 : sift_caves_partial_solve_wit_22 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_23 : sift_caves_partial_solve_wit_23 (programVariables := programVariables)
  proof_of_sift_caves_partial_solve_wit_24 : sift_caves_partial_solve_wit_24 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_2 : sort_caves_safety_wit_2 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_3 : sort_caves_safety_wit_3 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_4 : sort_caves_safety_wit_4 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_5 : sort_caves_safety_wit_5 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_6 : sort_caves_safety_wit_6 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_7 : sort_caves_safety_wit_7 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_8 : sort_caves_safety_wit_8 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_9 : sort_caves_safety_wit_9 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_10 : sort_caves_safety_wit_10 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_11 : sort_caves_safety_wit_11 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_12 : sort_caves_safety_wit_12 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_13 : sort_caves_safety_wit_13 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_14 : sort_caves_safety_wit_14 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_15 : sort_caves_safety_wit_15 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_16 : sort_caves_safety_wit_16 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_17 : sort_caves_safety_wit_17 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_18 : sort_caves_safety_wit_18 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_19 : sort_caves_safety_wit_19 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_20 : sort_caves_safety_wit_20 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_21 : sort_caves_safety_wit_21 (programVariables := programVariables)
  proof_of_sort_caves_partial_solve_wit_1 : sort_caves_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_sort_caves_partial_solve_wit_2 : sort_caves_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_sort_caves_partial_solve_wit_3 : sort_caves_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_sort_caves_partial_solve_wit_4 : sort_caves_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_sort_caves_partial_solve_wit_5 : sort_caves_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_sort_caves_partial_solve_wit_6 : sort_caves_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_sort_caves_partial_solve_wit_7 : sort_caves_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_sort_caves_partial_solve_wit_8 : sort_caves_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_sort_caves_partial_solve_wit_9 : sort_caves_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_sort_caves_partial_solve_wit_10 : sort_caves_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_solver_safety_wit_1 : solver_safety_wit_1 (programVariables := programVariables)
  proof_of_solver_safety_wit_2 : solver_safety_wit_2 (programVariables := programVariables)
  proof_of_solver_safety_wit_3 : solver_safety_wit_3 (programVariables := programVariables)
  proof_of_solver_safety_wit_7 : solver_safety_wit_7 (programVariables := programVariables)
  proof_of_solver_safety_wit_8 : solver_safety_wit_8 (programVariables := programVariables)
  proof_of_solver_safety_wit_9 : solver_safety_wit_9 (programVariables := programVariables)
  proof_of_solver_safety_wit_10 : solver_safety_wit_10 (programVariables := programVariables)
  proof_of_solver_return_wit_1 : solver_return_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_sift_caves_entail_wit_1 : sift_caves_entail_wit_1 (programVariables := programVariables)
  proof_of_sift_caves_entail_wit_2_1 : sift_caves_entail_wit_2_1 (programVariables := programVariables)
  proof_of_sift_caves_entail_wit_2_2 : sift_caves_entail_wit_2_2 (programVariables := programVariables)
  proof_of_sift_caves_entail_wit_2_3 : sift_caves_entail_wit_2_3 (programVariables := programVariables)
  proof_of_sift_caves_entail_wit_2_4 : sift_caves_entail_wit_2_4 (programVariables := programVariables)
  proof_of_sift_caves_entail_wit_2_5 : sift_caves_entail_wit_2_5 (programVariables := programVariables)
  proof_of_sift_caves_entail_wit_2_6 : sift_caves_entail_wit_2_6 (programVariables := programVariables)
  proof_of_sift_caves_entail_wit_3_1 : sift_caves_entail_wit_3_1 (programVariables := programVariables)
  proof_of_sift_caves_entail_wit_3_2 : sift_caves_entail_wit_3_2 (programVariables := programVariables)
  proof_of_sift_caves_return_wit_1 : sift_caves_return_wit_1 (programVariables := programVariables)
  proof_of_sift_caves_return_wit_2 : sift_caves_return_wit_2 (programVariables := programVariables)
  proof_of_sift_caves_return_wit_3 : sift_caves_return_wit_3 (programVariables := programVariables)
  proof_of_sift_caves_return_wit_4 : sift_caves_return_wit_4 (programVariables := programVariables)
  proof_of_sort_caves_safety_wit_1 : sort_caves_safety_wit_1 (programVariables := programVariables)
  proof_of_sort_caves_entail_wit_1 : sort_caves_entail_wit_1 (programVariables := programVariables)
  proof_of_sort_caves_entail_wit_2 : sort_caves_entail_wit_2 (programVariables := programVariables)
  proof_of_sort_caves_entail_wit_3 : sort_caves_entail_wit_3 (programVariables := programVariables)
  proof_of_sort_caves_entail_wit_4 : sort_caves_entail_wit_4 (programVariables := programVariables)
  proof_of_sort_caves_entail_wit_5 : sort_caves_entail_wit_5 (programVariables := programVariables)
  proof_of_sort_caves_entail_wit_6 : sort_caves_entail_wit_6 (programVariables := programVariables)
  proof_of_sort_caves_return_wit_1 : sort_caves_return_wit_1 (programVariables := programVariables)
  proof_of_sort_caves_partial_solve_wit_1_pure : sort_caves_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_solver_safety_wit_4 : solver_safety_wit_4 (programVariables := programVariables)
  proof_of_solver_safety_wit_5 : solver_safety_wit_5 (programVariables := programVariables)
  proof_of_solver_safety_wit_6 : solver_safety_wit_6 (programVariables := programVariables)
  proof_of_solver_entail_wit_1 : solver_entail_wit_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1 (programVariables := programVariables)
  proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2 (programVariables := programVariables)
  proof_of_solver_entail_wit_3 : solver_entail_wit_3 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_goal
