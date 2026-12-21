import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program
import SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance discretize_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def swap_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : (List Int)) (arr : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) ,
  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth i l (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l (0 : Int))) (l)))))
|--
  (intArray.full arr n ((@replace_Znth Int) (j) (((@Znth Int) (i) (l) ((0 : Int)))) (((@replace_Znth Int) (i) (((@Znth Int) (j) (l) ((0 : Int)))) (l)))))

noncomputable def swap_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : (List Int)) (arr : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) ,
  (intArray.full arr n l)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) n l)

noncomputable def swap_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : (List Int)) (arr : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) ,
  (intArray.full arr n l)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |-> ((Znth j l (0 : Int))))
  ** (intArray.missing_i arr j (0 : Int) n l)

noncomputable def swap_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : (List Int)) (arr : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) ,
  (intArray.full arr n l)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i arr i (0 : Int) n l)

noncomputable def swap_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : (List Int)) (arr : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) ,
  (intArray.full arr n ((@replace_Znth Int) (i) ((Znth j l (0 : Int))) (l)))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i arr j (0 : Int) n ((@replace_Znth Int) (i) ((Znth j l (0 : Int))) (l)))

noncomputable def partition_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full arr n l)
  ** ((( &( "pivot" ) )) # Int |-> ((Znth high l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
|--
  “ ((low - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (low - 1)) ”

noncomputable def partition_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full arr n l)
  ** ((( &( "pivot" ) )) # Int |-> ((Znth high l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j)) ,
  (intArray.full arr n l1)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def partition_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j)) ,
  (intArray.full arr n l1)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j)) ,
  (intArray.full arr n ((@replace_Znth Int) (j) (((@Znth Int) ((i + 1)) (l1) ((0 : Int)))) (((@replace_Znth Int) ((i + 1)) (((@Znth Int) (j) (l1) ((0 : Int)))) (l1)))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def partition_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j)) ,
  (intArray.full arr n ((@replace_Znth Int) (j) (((@Znth Int) ((i + 1)) (l1) ((0 : Int)))) (((@replace_Znth Int) ((i + 1)) (((@Znth Int) (j) (l1) ((0 : Int)))) (l1)))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) > pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j)) ,
  (intArray.full arr n l1)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def partition_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) > pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j)) ,
  (intArray.full arr n l1)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l1)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def partition_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j)) ,
  (intArray.full arr n ((@replace_Znth Int) (high) (((@Znth Int) ((i + 1)) (l1) ((0 : Int)))) (((@replace_Znth Int) ((i + 1)) (((@Znth Int) (high) (l1) ((0 : Int)))) (l1)))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def partition_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j)) ,
  (intArray.full arr n ((@replace_Znth Int) (high) (((@Znth Int) ((i + 1)) (l1) ((0 : Int)))) (((@replace_Znth Int) ((i + 1)) (((@Znth Int) (high) (l1) ((0 : Int)))) (l1)))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) ,
  (intArray.full arr n l)
|--
  EX l1 : (List Int),
  “ ((Znth high l (0 : Int)) = ((@Znth Int) (high) (l) ((0 : Int)))) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((low - 1) <= (low - 1)) ” &&
  “ ((low - 1) < low) ” &&
  “ (low <= high) ” &&
  “ (partition_scan_inv l l1 low high (Znth high l (0 : Int)) (low - 1) low) ”
  &&  (intArray.full arr n l1)
) ∨
(
forall (l : (List Int)) (n : Int) (low : Int) (high : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) ,
  TT && emp 
|--
  “ (partition_scan_inv l l low high (Znth high l (0 : Int)) (low - 1) low) ”
  &&  emp
)

noncomputable def partition_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) ,
  (partition_scan_inv l l low high (Znth high l (0 : Int)) (low - 1) low)

noncomputable def partition_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j)) ,
  (intArray.full arr n ((@replace_Znth Int) (j) (((@Znth Int) ((i + 1)) (l1) ((0 : Int)))) (((@replace_Znth Int) ((i + 1)) (((@Znth Int) (j) (l1) ((0 : Int)))) (l1)))))
|--
  EX l1_2 : (List Int),
  “ (pivot = ((@Znth Int) (high) (l) ((0 : Int)))) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((low - 1) <= (i + 1)) ” &&
  “ ((i + 1) < (j + 1)) ” &&
  “ ((j + 1) <= high) ” &&
  “ (partition_scan_inv l l1_2 low high pivot (i + 1) (j + 1)) ”
  &&  (intArray.full arr n l1_2)
) ∨
(
forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j)) ,
  TT && emp 
|--
  “ (partition_scan_inv l ((@replace_Znth Int) (j) (((@Znth Int) ((i + 1)) (l1) ((0 : Int)))) (((@replace_Znth Int) ((i + 1)) (((@Znth Int) (j) (l1) ((0 : Int)))) (l1)))) low high pivot (i + 1) (j + 1)) ”
  &&  emp
)

noncomputable def partition_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j)) ,
  (partition_scan_inv l ((@replace_Znth Int) (j) (((@Znth Int) ((i + 1)) (l1) ((0 : Int)))) (((@replace_Znth Int) ((i + 1)) (((@Znth Int) (j) (l1) ((0 : Int)))) (l1)))) low high pivot (i + 1) (j + 1))

noncomputable def partition_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) > pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j)) ,
  (intArray.full arr n l1)
|--
  EX l1_2 : (List Int),
  “ (pivot = ((@Znth Int) (high) (l) ((0 : Int)))) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < (j + 1)) ” &&
  “ ((j + 1) <= high) ” &&
  “ (partition_scan_inv l l1_2 low high pivot i (j + 1)) ”
  &&  (intArray.full arr n l1_2)
) ∨
(
forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) > pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j)) ,
  TT && emp 
|--
  “ (partition_scan_inv l l1 low high pivot i (j + 1)) ”
  &&  emp
)

noncomputable def partition_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) > pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j)) ,
  (partition_scan_inv l l1 low high pivot i (j + 1))

noncomputable def partition_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j)) ,
  (intArray.full arr n ((@replace_Znth Int) (high) (((@Znth Int) ((i + 1)) (l1) ((0 : Int)))) (((@replace_Znth Int) ((i + 1)) (((@Znth Int) (high) (l1) ((0 : Int)))) (l1)))))
|--
  EX l1_2 : (List Int),
  “ (low <= (i + 1)) ” &&
  “ ((i + 1) <= high) ” &&
  “ (permutation l l1_2) ” &&
  “ (same_outside_range l l1_2 low high) ” &&
  “ (partitioned_at l1_2 low high (i + 1)) ”
  &&  (intArray.full arr n l1_2)
) ∨
(
forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j)) ,
  TT && emp 
|--
  “ (partitioned_at ((@replace_Znth Int) (high) (((@Znth Int) ((i + 1)) (l1) ((0 : Int)))) (((@replace_Znth Int) ((i + 1)) (((@Znth Int) (high) (l1) ((0 : Int)))) (l1)))) low high (i + 1)) ” &&
  “ (same_outside_range l ((@replace_Znth Int) (high) (((@Znth Int) ((i + 1)) (l1) ((0 : Int)))) (((@replace_Znth Int) ((i + 1)) (((@Znth Int) (high) (l1) ((0 : Int)))) (l1)))) low high) ” &&
  “ (permutation l ((@replace_Znth Int) (high) (((@Znth Int) ((i + 1)) (l1) ((0 : Int)))) (((@replace_Znth Int) ((i + 1)) (((@Znth Int) (high) (l1) ((0 : Int)))) (l1))))) ”
  &&  emp
)

noncomputable def partition_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j)) ,
  (partitioned_at ((@replace_Znth Int) (high) (((@Znth Int) ((i + 1)) (l1) ((0 : Int)))) (((@replace_Znth Int) ((i + 1)) (((@Znth Int) (high) (l1) ((0 : Int)))) (l1)))) low high (i + 1))

noncomputable def partition_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j)) ,
  (same_outside_range l ((@replace_Znth Int) (high) (((@Znth Int) ((i + 1)) (l1) ((0 : Int)))) (((@replace_Znth Int) ((i + 1)) (((@Znth Int) (high) (l1) ((0 : Int)))) (l1)))) low high)

noncomputable def partition_return_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j)) ,
  (permutation l ((@replace_Znth Int) (high) (((@Znth Int) ((i + 1)) (l1) ((0 : Int)))) (((@replace_Znth Int) ((i + 1)) (((@Znth Int) (high) (l1) ((0 : Int)))) (l1)))))

noncomputable def partition_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) ,
forall (PreH1 : ((0 : Int) <= low)) (PreH2 : (low <= high)) (PreH3 : (high < n)) ,
  (intArray.full arr n l)
|--
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ”
  &&  (((arr + (high * sizeof(INT)))) # Int |-> ((Znth high l (0 : Int))))
  ** (intArray.missing_i arr high (0 : Int) n l)

noncomputable def partition_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < high)) (PreH2 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j)) ,
  (intArray.full arr n l1)
|--
  “ (j < high) ” &&
  “ (pivot = ((@Znth Int) (high) (l) ((0 : Int)))) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (partition_scan_inv l l1 low high pivot i j) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |-> ((Znth j l1 (0 : Int))))
  ** (intArray.missing_i arr j (0 : Int) n l1)

noncomputable def partition_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH2 : (j < high)) (PreH3 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (partition_scan_inv l l1 low high pivot i j)) ,
  (intArray.full arr n l1)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((Znth j l1 (0 : Int)) <= pivot) ” &&
  “ (j < high) ” &&
  “ (pivot = ((@Znth Int) (high) (l) ((0 : Int)))) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (partition_scan_inv l l1 low high pivot i j) ”
  &&  (intArray.full arr n l1)

noncomputable def partition_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = ((@Znth Int) (high) (l) ((0 : Int))))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (partition_scan_inv l l1 low high pivot i j)) ,
  (intArray.full arr n l1)
|--
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) < n) ” &&
  “ ((0 : Int) <= high) ” &&
  “ (high < n) ” &&
  “ (j >= high) ” &&
  “ (pivot = ((@Znth Int) (high) (l) ((0 : Int)))) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (partition_scan_inv l l1 low high pivot i j) ”
  &&  (intArray.full arr n l1)

noncomputable def quicksort_range_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (permutation l l1)) (PreH5 : (same_outside_range l l1 left right)) (PreH6 : (partitioned_at l1 left right retval)) (PreH7 : (left < right)) (PreH8 : ((0 : Int) <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((-1) <= right)) (PreH11 : (right < n)) ,
  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((retval - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval - 1)) ”

noncomputable def quicksort_range_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (permutation l l1)) (PreH5 : (same_outside_range l l1 left right)) (PreH6 : (partitioned_at l1 left right retval)) (PreH7 : (left < right)) (PreH8 : ((0 : Int) <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((-1) <= right)) (PreH11 : (right < n)) ,
  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_range_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval >= right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (permutation l l1)) (PreH6 : (same_outside_range l l1 left right)) (PreH7 : (partitioned_at l1 left right retval)) (PreH8 : (left < right)) (PreH9 : ((0 : Int) <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)) ,
  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ False ”

noncomputable def quicksort_range_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval < right)) (PreH2 : (permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (sorted_range l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (intArray.full arr n l1_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((retval + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval + 1)) ”

noncomputable def quicksort_range_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval < right)) (PreH2 : (permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (sorted_range l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (intArray.full arr n l1_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_range_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (permutation l l1)) (PreH6 : (same_outside_range l l1 left right)) (PreH7 : (partitioned_at l1 left right retval)) (PreH8 : (left < right)) (PreH9 : ((0 : Int) <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)) ,
  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((retval + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval + 1)) ”

noncomputable def quicksort_range_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (permutation l l1)) (PreH6 : (same_outside_range l l1 left right)) (PreH7 : (partitioned_at l1 left right retval)) (PreH8 : (left < right)) (PreH9 : ((0 : Int) <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)) ,
  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_range_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) (l1_3 : (List Int)) ,
forall (PreH1 : (permutation l1_2 l1_3)) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1) right)) (PreH3 : (sorted_range l1_3 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (permutation l1 l1_2)) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH7 : (sorted_range l1_2 left (retval - 1))) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (permutation l l1)) (PreH12 : (same_outside_range l l1 left right)) (PreH13 : (partitioned_at l1 left right retval)) (PreH14 : (left < right)) (PreH15 : ((0 : Int) <= n)) (PreH16 : ((0 : Int) <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)) ,
  (intArray.full arr n l1_3)
|--
  EX l1_4 : (List Int),
  “ (permutation l l1_4) ” &&
  “ (same_outside_range l l1_4 left right) ” &&
  “ (sorted_range l1_4 left right) ”
  &&  (intArray.full arr n l1_4)
) ∨
(
forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) (l1_3 : (List Int)) ,
forall (PreH1 : (permutation l1_2 l1_3)) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1) right)) (PreH3 : (sorted_range l1_3 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (permutation l1 l1_2)) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH7 : (sorted_range l1_2 left (retval - 1))) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (permutation l l1)) (PreH12 : (same_outside_range l l1 left right)) (PreH13 : (partitioned_at l1 left right retval)) (PreH14 : (left < right)) (PreH15 : ((0 : Int) <= n)) (PreH16 : ((0 : Int) <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)) ,
  TT && emp 
|--
  “ (sorted_range l1_3 left right) ” &&
  “ (same_outside_range l l1_3 left right) ” &&
  “ (permutation l l1_3) ”
  &&  emp
)

noncomputable def quicksort_range_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) (l1_3 : (List Int)) ,
forall (PreH1 : (permutation l1_2 l1_3)) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1) right)) (PreH3 : (sorted_range l1_3 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (permutation l1 l1_2)) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH7 : (sorted_range l1_2 left (retval - 1))) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (permutation l l1)) (PreH12 : (same_outside_range l l1 left right)) (PreH13 : (partitioned_at l1 left right retval)) (PreH14 : (left < right)) (PreH15 : ((0 : Int) <= n)) (PreH16 : ((0 : Int) <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)) ,
  (sorted_range l1_3 left right)

noncomputable def quicksort_range_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) (l1_3 : (List Int)) ,
forall (PreH1 : (permutation l1_2 l1_3)) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1) right)) (PreH3 : (sorted_range l1_3 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (permutation l1 l1_2)) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH7 : (sorted_range l1_2 left (retval - 1))) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (permutation l l1)) (PreH12 : (same_outside_range l l1 left right)) (PreH13 : (partitioned_at l1 left right retval)) (PreH14 : (left < right)) (PreH15 : ((0 : Int) <= n)) (PreH16 : ((0 : Int) <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)) ,
  (same_outside_range l l1_3 left right)

noncomputable def quicksort_range_return_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) (l1_3 : (List Int)) ,
forall (PreH1 : (permutation l1_2 l1_3)) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1) right)) (PreH3 : (sorted_range l1_3 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (permutation l1 l1_2)) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH7 : (sorted_range l1_2 left (retval - 1))) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (permutation l l1)) (PreH12 : (same_outside_range l l1 left right)) (PreH13 : (partitioned_at l1 left right retval)) (PreH14 : (left < right)) (PreH15 : ((0 : Int) <= n)) (PreH16 : ((0 : Int) <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)) ,
  (permutation l l1_3)

noncomputable def quicksort_range_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (permutation l1 l1_2)) (PreH2 : (same_outside_range l1 l1_2 (retval + 1) right)) (PreH3 : (sorted_range l1_2 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (intArray.full arr n l1_2)
|--
  EX l1_3 : (List Int),
  “ (permutation l l1_3) ” &&
  “ (same_outside_range l l1_3 left right) ” &&
  “ (sorted_range l1_3 left right) ”
  &&  (intArray.full arr n l1_3)
) ∨
(
forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (permutation l1 l1_2)) (PreH2 : (same_outside_range l1 l1_2 (retval + 1) right)) (PreH3 : (sorted_range l1_2 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  TT && emp 
|--
  “ (sorted_range l1_2 left right) ” &&
  “ (same_outside_range l l1_2 left right) ” &&
  “ (permutation l l1_2) ”
  &&  emp
)

noncomputable def quicksort_range_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (permutation l1 l1_2)) (PreH2 : (same_outside_range l1 l1_2 (retval + 1) right)) (PreH3 : (sorted_range l1_2 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (sorted_range l1_2 left right)

noncomputable def quicksort_range_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (permutation l1 l1_2)) (PreH2 : (same_outside_range l1 l1_2 (retval + 1) right)) (PreH3 : (sorted_range l1_2 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (same_outside_range l l1_2 left right)

noncomputable def quicksort_range_return_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (permutation l1 l1_2)) (PreH2 : (same_outside_range l1 l1_2 (retval + 1) right)) (PreH3 : (sorted_range l1_2 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (permutation l l1_2)

noncomputable def quicksort_range_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval >= right)) (PreH2 : (permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (sorted_range l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (intArray.full arr n l1_2)
|--
  EX l1_3 : (List Int),
  “ (permutation l l1_3) ” &&
  “ (same_outside_range l l1_3 left right) ” &&
  “ (sorted_range l1_3 left right) ”
  &&  (intArray.full arr n l1_3)
) ∨
(
forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval >= right)) (PreH2 : (permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (sorted_range l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  TT && emp 
|--
  “ (sorted_range l1_2 left right) ” &&
  “ (same_outside_range l l1_2 left right) ” &&
  “ (permutation l l1_2) ”
  &&  emp
)

noncomputable def quicksort_range_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval >= right)) (PreH2 : (permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (sorted_range l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (sorted_range l1_2 left right)

noncomputable def quicksort_range_return_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval >= right)) (PreH2 : (permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (sorted_range l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (same_outside_range l l1_2 left right)

noncomputable def quicksort_range_return_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval >= right)) (PreH2 : (permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (sorted_range l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (permutation l l1_2)

noncomputable def quicksort_range_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)) ,
  (intArray.full arr n l)
|--
  EX l1 : (List Int),
  “ (permutation l l1) ” &&
  “ (same_outside_range l l1 left right) ” &&
  “ (sorted_range l1 left right) ”
  &&  (intArray.full arr n l1)
) ∨
(
forall (l : (List Int)) (n : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)) ,
  TT && emp 
|--
  “ (sorted_range l left right) ” &&
  “ (same_outside_range l l left right) ” &&
  “ (permutation l l) ”
  &&  emp
)

noncomputable def quicksort_range_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)) ,
  (sorted_range l left right)

noncomputable def quicksort_range_return_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)) ,
  (same_outside_range l l left right)

noncomputable def quicksort_range_return_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)) ,
  (permutation l l)

noncomputable def quicksort_range_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)) ,
  (intArray.full arr n l)
|--
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (left < right) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ”
  &&  (intArray.full arr n l)

noncomputable def quicksort_range_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (permutation l l1)) (PreH5 : (same_outside_range l l1 left right)) (PreH6 : (partitioned_at l1 left right retval)) (PreH7 : (left < right)) (PreH8 : ((0 : Int) <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((-1) <= right)) (PreH11 : (right < n)) ,
  (intArray.full arr n l1)
|--
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= (retval - 1)) ” &&
  “ ((retval - 1) < n) ” &&
  “ (retval > left) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (permutation l l1) ” &&
  “ (same_outside_range l l1 left right) ” &&
  “ (partitioned_at l1 left right retval) ” &&
  “ (left < right) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ”
  &&  (intArray.full arr n l1)

noncomputable def quicksort_range_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval < right)) (PreH2 : (permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (sorted_range l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (intArray.full arr n l1_2)
|--
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (retval + 1)) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ” &&
  “ (retval < right) ” &&
  “ (permutation l1 l1_2) ” &&
  “ (same_outside_range l1 l1_2 left (retval - 1)) ” &&
  “ (sorted_range l1_2 left (retval - 1)) ” &&
  “ (retval > left) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (permutation l l1) ” &&
  “ (same_outside_range l l1 left right) ” &&
  “ (partitioned_at l1 left right retval) ” &&
  “ (left < right) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ”
  &&  (intArray.full arr n l1_2)

noncomputable def quicksort_range_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (permutation l l1)) (PreH6 : (same_outside_range l l1 left right)) (PreH7 : (partitioned_at l1 left right retval)) (PreH8 : (left < right)) (PreH9 : ((0 : Int) <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)) ,
  (intArray.full arr n l1)
|--
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (retval + 1)) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ” &&
  “ (retval < right) ” &&
  “ (retval <= left) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (permutation l l1) ” &&
  “ (same_outside_range l l1 left right) ” &&
  “ (partitioned_at l1 left right retval) ” &&
  “ (left < right) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ”
  &&  (intArray.full arr n l1)

noncomputable def int_array_quicksort_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def int_array_quicksort_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def int_array_quicksort_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def int_array_quicksort_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (permutation l l1)) (PreH2 : (same_outside_range l l1 (0 : Int) (n - 1))) (PreH3 : (sorted_range l1 (0 : Int) (n - 1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) ,
  (intArray.full arr n l1)
|--
  EX l1_2 : (List Int),
  “ (permutation l l1_2) ” &&
  “ (increasing l1_2) ”
  &&  (intArray.full arr n l1_2)
) ∨
(
forall (l : (List Int)) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (permutation l l1)) (PreH2 : (same_outside_range l l1 (0 : Int) (n - 1))) (PreH3 : (sorted_range l1 (0 : Int) (n - 1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) ,
  TT && emp 
|--
  “ (increasing l1) ”
  &&  emp
)

noncomputable def int_array_quicksort_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (permutation l l1)) (PreH2 : (same_outside_range l l1 (0 : Int) (n - 1))) (PreH3 : (sorted_range l1 (0 : Int) (n - 1))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) ,
  (increasing l1)

noncomputable def int_array_quicksort_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) ,
  (intArray.full arr n l)
|--
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((-1) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ”
  &&  (intArray.full arr n l)

noncomputable def discretize_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "dest_map" ) )) # Ptr |-> (dest_map))
  ** (intArray.full src n src_l)
  ** (intArray.undef_full dest_map n)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def discretize_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) ,
  (intArray.full dest_map (i + 1) (((@sublist Int) ((0 : Int)) (i) (src_l)) ++ ((Znth i src_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg dest_map (i + 1) n)
  ** (intArray.full src n src_l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "dest_map" ) )) # Ptr |-> (dest_map))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def discretize_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) ,
  (intArray.full dest_map (i + 1) (((@sublist Int) ((0 : Int)) (i) (src_l)) ++ ((Znth i src_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg dest_map (i + 1) n)
  ** (intArray.full src n src_l)
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "dest_map" ) )) # Ptr |-> (dest_map))
  ** ((( &( "n" ) )) # Int |-> (n))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def discretize_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (l1 : (List Int)) ,
forall (PreH1 : (permutation src_l l1)) (PreH2 : (increasing l1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) ,
  ((( &( "slow" ) )) # Int |->_)
  ** (intArray.full dest_map n l1)
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "dest_map" ) )) # Ptr |-> (dest_map))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full src n src_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def discretize_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (l1 : (List Int)) ,
forall (PreH1 : (permutation src_l l1)) (PreH2 : (increasing l1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) ,
  ((( &( "fast" ) )) # Int |->_)
  ** ((( &( "slow" ) )) # Int |-> ((0 : Int)))
  ** (intArray.full dest_map n l1)
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "dest_map" ) )) # Ptr |-> (dest_map))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full src n src_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def discretize_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : ((Znth fast cur_l (0 : Int)) ≠ (Znth slow cur_l (0 : Int)))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  (intArray.full dest_map n cur_l)
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "dest_map" ) )) # Ptr |-> (dest_map))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "slow" ) )) # Int |-> (slow))
  ** ((( &( "fast" ) )) # Int |-> (fast))
  ** (intArray.full src n src_l)
|--
  “ ((slow + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (slow + 1)) ”

noncomputable def discretize_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : ((Znth fast cur_l (0 : Int)) ≠ (Znth slow cur_l (0 : Int)))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  (intArray.full dest_map n cur_l)
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "dest_map" ) )) # Ptr |-> (dest_map))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "slow" ) )) # Int |-> (slow))
  ** ((( &( "fast" ) )) # Int |-> (fast))
  ** (intArray.full src n src_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def discretize_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : ((Znth fast cur_l (0 : Int)) ≠ (Znth slow cur_l (0 : Int)))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  (intArray.full dest_map n ((@replace_Znth Int) ((slow + 1)) ((Znth fast cur_l (0 : Int))) (cur_l)))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "dest_map" ) )) # Ptr |-> (dest_map))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "slow" ) )) # Int |-> ((slow + 1)))
  ** ((( &( "fast" ) )) # Int |-> (fast))
  ** (intArray.full src n src_l)
|--
  “ ((fast + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (fast + 1)) ”

noncomputable def discretize_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : ((Znth fast cur_l (0 : Int)) ≠ (Znth slow cur_l (0 : Int)))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  (intArray.full dest_map n ((@replace_Znth Int) ((slow + 1)) ((Znth fast cur_l (0 : Int))) (cur_l)))
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "dest_map" ) )) # Ptr |-> (dest_map))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "slow" ) )) # Int |-> ((slow + 1)))
  ** ((( &( "fast" ) )) # Int |-> (fast))
  ** (intArray.full src n src_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def discretize_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : ((Znth fast cur_l (0 : Int)) = (Znth slow cur_l (0 : Int)))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  (intArray.full dest_map n cur_l)
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "dest_map" ) )) # Ptr |-> (dest_map))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "slow" ) )) # Int |-> (slow))
  ** ((( &( "fast" ) )) # Int |-> (fast))
  ** (intArray.full src n src_l)
|--
  “ ((fast + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (fast + 1)) ”

noncomputable def discretize_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : ((Znth fast cur_l (0 : Int)) = (Znth slow cur_l (0 : Int)))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  (intArray.full dest_map n cur_l)
  ** ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "dest_map" ) )) # Ptr |-> (dest_map))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "slow" ) )) # Int |-> (slow))
  ** ((( &( "fast" ) )) # Int |-> (fast))
  ** (intArray.full src n src_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def discretize_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : (fast >= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= slow)) (PreH4 : (slow < fast)) (PreH5 : (1 <= fast)) (PreH6 : (fast <= n)) (PreH7 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "dest_map" ) )) # Ptr |-> (dest_map))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "slow" ) )) # Int |-> (slow))
  ** (intArray.full src n src_l)
  ** (intArray.full dest_map n cur_l)
|--
  “ ((slow + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (slow + 1)) ”

noncomputable def discretize_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : (fast >= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= slow)) (PreH4 : (slow < fast)) (PreH5 : (1 <= fast)) (PreH6 : (fast <= n)) (PreH7 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  ((( &( "src" ) )) # Ptr |-> (src))
  ** ((( &( "dest_map" ) )) # Ptr |-> (dest_map))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "slow" ) )) # Int |-> (slow))
  ** (intArray.full src n src_l)
  ** (intArray.full dest_map n cur_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def discretize_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) ,
  (intArray.full src n src_l)
  ** (intArray.undef_full dest_map n)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ”
  &&  (intArray.full src n src_l)
  ** (intArray.full dest_map (0 : Int) ((@sublist Int) ((0 : Int)) ((0 : Int)) (src_l)))
  ** (intArray.undef_seg dest_map (0 : Int) n)
) ∨
(
forall (src_l : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) ,
  TT && emp 
|--
  “ (((@sublist Int) ((0 : Int)) ((0 : Int)) (src_l)) = (@List.nil Int)) ”
  &&  emp
)

noncomputable def discretize_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (n : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) ,
  (((@sublist Int) ((0 : Int)) ((0 : Int)) (src_l)) = (@List.nil Int))

noncomputable def discretize_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) ,
  (intArray.full dest_map (i + 1) (((@sublist Int) ((0 : Int)) (i) (src_l)) ++ ((Znth i src_l (0 : Int)) :: (@List.nil Int))))
  ** (intArray.undef_seg dest_map (i + 1) n)
  ** (intArray.full src n src_l)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ”
  &&  (intArray.full src n src_l)
  ** (intArray.full dest_map (i + 1) ((@sublist Int) ((0 : Int)) ((i + 1)) (src_l)))
  ** (intArray.undef_seg dest_map (i + 1) n)
) ∨
(
forall (src_l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) ,
  TT && emp 
|--
  “ ((((@sublist Int) ((0 : Int)) (i) (src_l)) ++ ((Znth i src_l (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (src_l))) ”
  &&  emp
)

noncomputable def discretize_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (n : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) ,
  ((((@sublist Int) ((0 : Int)) (i) (src_l)) ++ ((Znth i src_l (0 : Int)) :: (@List.nil Int))) = ((@sublist Int) ((0 : Int)) ((i + 1)) (src_l)))

noncomputable def discretize_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) ,
  (intArray.full src n src_l)
  ** (intArray.full dest_map i ((@sublist Int) ((0 : Int)) (i) (src_l)))
  ** (intArray.undef_seg dest_map i n)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ”
  &&  (intArray.full src n src_l)
  ** (intArray.full dest_map n src_l)
) ∨
(
forall (src_l : (List Int)) (n : Int) (dest_map : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) ,
  (intArray.full dest_map i ((@sublist Int) ((0 : Int)) (i) (src_l)))
|--
  (intArray.full dest_map n src_l)
)

noncomputable def discretize_entail_wit_3_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (n : Int) (dest_map : Int) (i : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) ,
  (intArray.full dest_map i ((@sublist Int) ((0 : Int)) (i) (src_l)))
|--
  (intArray.full dest_map n src_l)

noncomputable def discretize_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (l1 : (List Int)) ,
forall (PreH1 : (permutation src_l l1)) (PreH2 : (increasing l1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) ,
  (intArray.full dest_map n l1)
  ** (intArray.full src n src_l)
|--
  EX sorted_l : (List Int), EX cur_l : (List Int),
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 1) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= n) ” &&
  “ (dedup_scan_inv src_l sorted_l cur_l (0 : Int) 1) ”
  &&  (intArray.full src n src_l)
  ** (intArray.full dest_map n cur_l)
) ∨
(
forall (src_l : (List Int)) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (permutation src_l l1)) (PreH2 : (increasing l1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) ,
  TT && emp 
|--
  EX sorted_l : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < 1) ” &&
  “ (1 <= 1) ” &&
  “ (dedup_scan_inv src_l sorted_l l1 (0 : Int) 1) ”
  &&  emp
)

noncomputable def discretize_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : ((Znth fast cur_l (0 : Int)) ≠ (Znth slow cur_l (0 : Int)))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  (intArray.full dest_map n ((@replace_Znth Int) ((slow + 1)) ((Znth fast cur_l (0 : Int))) (cur_l)))
  ** (intArray.full src n src_l)
|--
  EX sorted_l_2 : (List Int), EX cur_l_2 : (List Int),
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= (slow + 1)) ” &&
  “ ((slow + 1) < (fast + 1)) ” &&
  “ (1 <= (fast + 1)) ” &&
  “ ((fast + 1) <= n) ” &&
  “ (dedup_scan_inv src_l sorted_l_2 cur_l_2 (slow + 1) (fast + 1)) ”
  &&  (intArray.full src n src_l)
  ** (intArray.full dest_map n cur_l_2)
) ∨
(
forall (src_l : (List Int)) (n : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : ((Znth fast cur_l (0 : Int)) ≠ (Znth slow cur_l (0 : Int)))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  TT && emp 
|--
  EX sorted_l_2 : (List Int),
  “ ((0 : Int) <= (slow + 1)) ” &&
  “ ((slow + 1) < (fast + 1)) ” &&
  “ (1 <= (fast + 1)) ” &&
  “ ((fast + 1) <= n) ” &&
  “ (dedup_scan_inv src_l sorted_l_2 ((@replace_Znth Int) ((slow + 1)) ((Znth fast cur_l (0 : Int))) (cur_l)) (slow + 1) (fast + 1)) ”
  &&  emp
)

noncomputable def discretize_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : ((Znth fast cur_l (0 : Int)) = (Znth slow cur_l (0 : Int)))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  (intArray.full dest_map n cur_l)
  ** (intArray.full src n src_l)
|--
  EX sorted_l_2 : (List Int), EX cur_l_2 : (List Int),
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= slow) ” &&
  “ (slow < (fast + 1)) ” &&
  “ (1 <= (fast + 1)) ” &&
  “ ((fast + 1) <= n) ” &&
  “ (dedup_scan_inv src_l sorted_l_2 cur_l_2 slow (fast + 1)) ”
  &&  (intArray.full src n src_l)
  ** (intArray.full dest_map n cur_l_2)
) ∨
(
forall (src_l : (List Int)) (n : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : ((Znth fast cur_l (0 : Int)) = (Znth slow cur_l (0 : Int)))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  TT && emp 
|--
  EX sorted_l_2 : (List Int),
  “ (slow < (fast + 1)) ” &&
  “ (1 <= (fast + 1)) ” &&
  “ ((fast + 1) <= n) ” &&
  “ (dedup_scan_inv src_l sorted_l_2 cur_l slow (fast + 1)) ”
  &&  emp
)

noncomputable def discretize_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : (fast >= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= slow)) (PreH4 : (slow < fast)) (PreH5 : (1 <= fast)) (PreH6 : (fast <= n)) (PreH7 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  (intArray.full src n src_l)
  ** (intArray.full dest_map n cur_l)
|--
  EX out_l : (List Int),
  “ (discretize_result src_l out_l (slow + 1)) ”
  &&  (intArray.full src n src_l)
  ** (intArray.full dest_map n out_l)
) ∨
(
forall (src_l : (List Int)) (n : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : (fast >= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= slow)) (PreH4 : (slow < fast)) (PreH5 : (1 <= fast)) (PreH6 : (fast <= n)) (PreH7 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  TT && emp 
|--
  “ (discretize_result src_l cur_l (slow + 1)) ”
  &&  emp
)

noncomputable def discretize_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (n : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : (fast >= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= slow)) (PreH4 : (slow < fast)) (PreH5 : (1 <= fast)) (PreH6 : (fast <= n)) (PreH7 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  (discretize_result src_l cur_l (slow + 1))

noncomputable def discretize_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) ,
  (intArray.full src n src_l)
  ** (intArray.full dest_map i ((@sublist Int) ((0 : Int)) (i) (src_l)))
  ** (intArray.undef_seg dest_map i n)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ”
  &&  (((src + (i * sizeof(INT)))) # Int |-> ((Znth i src_l (0 : Int))))
  ** (intArray.missing_i src i (0 : Int) n src_l)
  ** (intArray.full dest_map i ((@sublist Int) ((0 : Int)) (i) (src_l)))
  ** (intArray.undef_seg dest_map i n)

noncomputable def discretize_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (i : Int) ,
forall (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= n)) ,
  (intArray.full src n src_l)
  ** (intArray.full dest_map i ((@sublist Int) ((0 : Int)) (i) (src_l)))
  ** (intArray.undef_seg dest_map i n)
|--
  “ (i < n) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ”
  &&  (((dest_map + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg dest_map (i + 1) n)
  ** (intArray.full src n src_l)
  ** (intArray.full dest_map i ((@sublist Int) ((0 : Int)) (i) (src_l)))

noncomputable def discretize_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) ,
  (intArray.full src n src_l)
  ** (intArray.full dest_map n src_l)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ”
  &&  (intArray.full dest_map n src_l)
  ** (intArray.full src n src_l)

noncomputable def discretize_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : (fast < n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= slow)) (PreH4 : (slow < fast)) (PreH5 : (1 <= fast)) (PreH6 : (fast <= n)) (PreH7 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  (intArray.full src n src_l)
  ** (intArray.full dest_map n cur_l)
|--
  “ (fast < n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= slow) ” &&
  “ (slow < fast) ” &&
  “ (1 <= fast) ” &&
  “ (fast <= n) ” &&
  “ (dedup_scan_inv src_l sorted_l cur_l slow fast) ”
  &&  (((dest_map + (fast * sizeof(INT)))) # Int |-> ((Znth fast cur_l (0 : Int))))
  ** (intArray.missing_i dest_map fast (0 : Int) n cur_l)
  ** (intArray.full src n src_l)

noncomputable def discretize_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : (fast < n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= slow)) (PreH4 : (slow < fast)) (PreH5 : (1 <= fast)) (PreH6 : (fast <= n)) (PreH7 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  (intArray.full dest_map n cur_l)
  ** (intArray.full src n src_l)
|--
  “ (fast < n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= slow) ” &&
  “ (slow < fast) ” &&
  “ (1 <= fast) ” &&
  “ (fast <= n) ” &&
  “ (dedup_scan_inv src_l sorted_l cur_l slow fast) ”
  &&  (((dest_map + (slow * sizeof(INT)))) # Int |-> ((Znth slow cur_l (0 : Int))))
  ** (intArray.missing_i dest_map slow (0 : Int) n cur_l)
  ** (intArray.full src n src_l)

noncomputable def discretize_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : ((Znth fast cur_l (0 : Int)) ≠ (Znth slow cur_l (0 : Int)))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  (intArray.full dest_map n cur_l)
  ** (intArray.full src n src_l)
|--
  “ ((Znth fast cur_l (0 : Int)) ≠ (Znth slow cur_l (0 : Int))) ” &&
  “ (fast < n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= slow) ” &&
  “ (slow < fast) ” &&
  “ (1 <= fast) ” &&
  “ (fast <= n) ” &&
  “ (dedup_scan_inv src_l sorted_l cur_l slow fast) ”
  &&  (((dest_map + (fast * sizeof(INT)))) # Int |-> ((Znth fast cur_l (0 : Int))))
  ** (intArray.missing_i dest_map fast (0 : Int) n cur_l)
  ** (intArray.full src n src_l)

noncomputable def discretize_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (src_l : (List Int)) (src : Int) (n : Int) (dest_map : Int) (sorted_l : (List Int)) (cur_l : (List Int)) (slow : Int) (fast : Int) ,
forall (PreH1 : ((Znth fast cur_l (0 : Int)) ≠ (Znth slow cur_l (0 : Int)))) (PreH2 : (fast < n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= slow)) (PreH5 : (slow < fast)) (PreH6 : (1 <= fast)) (PreH7 : (fast <= n)) (PreH8 : (dedup_scan_inv src_l sorted_l cur_l slow fast)) ,
  (intArray.full dest_map n cur_l)
  ** (intArray.full src n src_l)
|--
  “ ((Znth fast cur_l (0 : Int)) ≠ (Znth slow cur_l (0 : Int))) ” &&
  “ (fast < n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= slow) ” &&
  “ (slow < fast) ” &&
  “ (1 <= fast) ” &&
  “ (fast <= n) ” &&
  “ (dedup_scan_inv src_l sorted_l cur_l slow fast) ”
  &&  (((dest_map + ((slow + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i dest_map (slow + 1) (0 : Int) n cur_l)
  ** (intArray.full src n src_l)

noncomputable def query_forward_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) ,
forall (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l)) ,
  ((( &( "low" ) )) # Int |->_)
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** (intArray.full map map_size map_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def query_forward_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) ,
forall (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l)) ,
  ((( &( "high" ) )) # Int |->_)
  ** ((( &( "low" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** (intArray.full map map_size map_l)
|--
  “ ((map_size - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (map_size - 1)) ”
) ∨
(
forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) ,
forall (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l)) ,
  ((( &( "high" ) )) # Int |->_)
  ** ((( &( "low" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** (intArray.full map map_size map_l)
|--
  “ ((map_size - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (map_size - 1)) ”
)

noncomputable def query_forward_safety_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) ,
forall (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l)) ,
  ((( &( "high" ) )) # Int |->_)
  ** ((( &( "low" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** (intArray.full map map_size map_l)
|--
  “ ((map_size - 1) <= INT_MAX) ”

noncomputable def query_forward_safety_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) ,
forall (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l)) ,
  ((( &( "high" ) )) # Int |->_)
  ** ((( &( "low" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** (intArray.full map map_size map_l)
|--
  “ ((INT_MIN) <= (map_size - 1)) ”

noncomputable def query_forward_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) ,
forall (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l)) ,
  ((( &( "high" ) )) # Int |->_)
  ** ((( &( "low" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** (intArray.full map map_size map_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_forward_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full map map_size map_l)
|--
  “ ((low + (Z.quot (high - low) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (low + (Z.quot (high - low) 2))) ”
) ∨
(
forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full map map_size map_l)
|--
  “ ((low + (Z.quot (high - low) 2)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (low + (Z.quot (high - low) 2))) ”
)

noncomputable def query_forward_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full map map_size map_l)
|--
  “ ((low + (Z.quot (high - low) 2)) <= INT_MAX) ”

noncomputable def query_forward_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full map map_size map_l)
|--
  “ ((INT_MIN) <= (low + (Z.quot (high - low) 2))) ”

noncomputable def query_forward_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full map map_size map_l)
|--
  “ (((high - low) ≠ (INT_MIN)) ∨ (2 ≠ (-1))) ” &&
  “ (2 ≠ (0 : Int)) ”

noncomputable def query_forward_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full map map_size map_l)
|--
  “ ((high - low) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (high - low)) ”

noncomputable def query_forward_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  ((( &( "mid" ) )) # Int |->_)
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full map map_size map_l)
|--
  “ (2 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 2) ”

noncomputable def query_forward_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (mid : Int) (high : Int) ,
forall (PreH1 : ((Znth mid map_l (0 : Int)) < target)) (PreH2 : ((Znth mid map_l (0 : Int)) ≠ target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high)) ,
  (intArray.full map map_size map_l)
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "high" ) )) # Int |-> (high))
|--
  “ ((mid + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (mid + 1)) ”

noncomputable def query_forward_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (mid : Int) (high : Int) ,
forall (PreH1 : ((Znth mid map_l (0 : Int)) < target)) (PreH2 : ((Znth mid map_l (0 : Int)) ≠ target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high)) ,
  (intArray.full map map_size map_l)
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "high" ) )) # Int |-> (high))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_forward_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (mid : Int) (high : Int) ,
forall (PreH1 : ((Znth mid map_l (0 : Int)) >= target)) (PreH2 : ((Znth mid map_l (0 : Int)) ≠ target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high)) ,
  (intArray.full map map_size map_l)
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "high" ) )) # Int |-> (high))
|--
  “ ((mid - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (mid - 1)) ”

noncomputable def query_forward_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (mid : Int) (high : Int) ,
forall (PreH1 : ((Znth mid map_l (0 : Int)) >= target)) (PreH2 : ((Znth mid map_l (0 : Int)) ≠ target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high)) ,
  (intArray.full map map_size map_l)
  ** ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "mid" ) )) # Int |-> (mid))
  ** ((( &( "high" ) )) # Int |-> (high))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_forward_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low > high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full map map_size map_l)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def query_forward_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low > high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  ((( &( "map" ) )) # Ptr |-> (map))
  ** ((( &( "map_size" ) )) # Int |-> (map_size))
  ** ((( &( "target" ) )) # Int |-> (target))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** (intArray.full map map_size map_l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def query_forward_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) ,
forall (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l)) ,
  (intArray.full map map_size map_l)
|--
  “ (map_size <= 50000) ” &&
  “ (strict_increasing map_l) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((map_size - 1) + 1)) ” &&
  “ ((map_size - 1) < map_size) ” &&
  “ (query_forward_search_inv map_l map_size target (0 : Int) (map_size - 1)) ”
  &&  (intArray.full map map_size map_l)
) ∨
(
forall (map_l : (List Int)) (map_size : Int) (target : Int) ,
forall (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l)) ,
  TT && emp 
|--
  “ (query_forward_search_inv map_l map_size target (0 : Int) (map_size - 1)) ” &&
  “ ((0 : Int) <= ((map_size - 1) + 1)) ”
  &&  emp
)

noncomputable def query_forward_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map_size : Int) (target : Int) ,
forall (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l)) ,
  (query_forward_search_inv map_l map_size target (0 : Int) (map_size - 1))

noncomputable def query_forward_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map_size : Int) ,
forall (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l)) ,
  ((0 : Int) <= ((map_size - 1) + 1))

noncomputable def query_forward_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  (intArray.full map map_size map_l)
|--
  “ (map_size <= 50000) ” &&
  “ (strict_increasing map_l) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= (low + (Z.quot (high - low) 2))) ” &&
  “ ((low + (Z.quot (high - low) 2)) <= high) ” &&
  “ (high < map_size) ” &&
  “ (query_forward_search_inv map_l map_size target low high) ”
  &&  (intArray.full map map_size map_l)
) ∨
(
forall (map_l : (List Int)) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  TT && emp 
|--
  “ ((low + (Z.quot (high - low) 2)) <= high) ” &&
  “ (low <= (low + (Z.quot (high - low) 2))) ”
  &&  emp
)

noncomputable def query_forward_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  ((low + (Z.quot (high - low) 2)) <= high)

noncomputable def query_forward_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low <= high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  (low <= (low + (Z.quot (high - low) 2)))

noncomputable def query_forward_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (mid : Int) (high : Int) ,
forall (PreH1 : ((Znth mid map_l (0 : Int)) < target)) (PreH2 : ((Znth mid map_l (0 : Int)) ≠ target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high)) ,
  (intArray.full map map_size map_l)
|--
  “ (map_size <= 50000) ” &&
  “ (strict_increasing map_l) ” &&
  “ ((0 : Int) <= (mid + 1)) ” &&
  “ ((mid + 1) <= (high + 1)) ” &&
  “ (high < map_size) ” &&
  “ (query_forward_search_inv map_l map_size target (mid + 1) high) ”
  &&  (intArray.full map map_size map_l)
) ∨
(
forall (map_l : (List Int)) (map_size : Int) (target : Int) (low : Int) (mid : Int) (high : Int) ,
forall (PreH1 : ((Znth mid map_l (0 : Int)) < target)) (PreH2 : ((Znth mid map_l (0 : Int)) ≠ target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high)) ,
  TT && emp 
|--
  “ (query_forward_search_inv map_l map_size target (mid + 1) high) ”
  &&  emp
)

noncomputable def query_forward_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map_size : Int) (target : Int) (low : Int) (mid : Int) (high : Int) ,
forall (PreH1 : ((Znth mid map_l (0 : Int)) < target)) (PreH2 : ((Znth mid map_l (0 : Int)) ≠ target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high)) ,
  (query_forward_search_inv map_l map_size target (mid + 1) high)

noncomputable def query_forward_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (mid : Int) (high : Int) ,
forall (PreH1 : ((Znth mid map_l (0 : Int)) >= target)) (PreH2 : ((Znth mid map_l (0 : Int)) ≠ target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high)) ,
  (intArray.full map map_size map_l)
|--
  “ (map_size <= 50000) ” &&
  “ (strict_increasing map_l) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= ((mid - 1) + 1)) ” &&
  “ ((mid - 1) < map_size) ” &&
  “ (query_forward_search_inv map_l map_size target low (mid - 1)) ”
  &&  (intArray.full map map_size map_l)
) ∨
(
forall (map_l : (List Int)) (map_size : Int) (target : Int) (low : Int) (mid : Int) (high : Int) ,
forall (PreH1 : ((Znth mid map_l (0 : Int)) >= target)) (PreH2 : ((Znth mid map_l (0 : Int)) ≠ target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high)) ,
  TT && emp 
|--
  “ (query_forward_search_inv map_l map_size target low (mid - 1)) ”
  &&  emp
)

noncomputable def query_forward_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map_size : Int) (target : Int) (low : Int) (mid : Int) (high : Int) ,
forall (PreH1 : ((Znth mid map_l (0 : Int)) >= target)) (PreH2 : ((Znth mid map_l (0 : Int)) ≠ target)) (PreH3 : (map_size <= 50000)) (PreH4 : (strict_increasing map_l)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= mid)) (PreH7 : (mid <= high)) (PreH8 : (high < map_size)) (PreH9 : (query_forward_search_inv map_l map_size target low high)) ,
  (query_forward_search_inv map_l map_size target low (mid - 1))

noncomputable def query_forward_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low > high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  (intArray.full map map_size map_l)
|--
  “ (query_forward_result map_l target (-1)) ”
  &&  (intArray.full map map_size map_l)
) ∨
(
forall (map_l : (List Int)) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low > high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  TT && emp 
|--
  “ (query_forward_result map_l target (-1)) ”
  &&  emp
)

noncomputable def query_forward_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map_size : Int) (target : Int) (low : Int) (high : Int) ,
forall (PreH1 : (low > high)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= (high + 1))) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  (query_forward_result map_l target (-1))

noncomputable def query_forward_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (mid : Int) (high : Int) ,
forall (PreH1 : ((Znth mid map_l (0 : Int)) = target)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= mid)) (PreH6 : (mid <= high)) (PreH7 : (high < map_size)) (PreH8 : (query_forward_search_inv map_l map_size target low high)) ,
  (intArray.full map map_size map_l)
|--
  “ (query_forward_result map_l target mid) ”
  &&  (intArray.full map map_size map_l)
) ∨
(
forall (map_l : (List Int)) (map_size : Int) (target : Int) (low : Int) (mid : Int) (high : Int) ,
forall (PreH1 : ((Znth mid map_l (0 : Int)) = target)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= mid)) (PreH6 : (mid <= high)) (PreH7 : (high < map_size)) (PreH8 : (query_forward_search_inv map_l map_size target low high)) ,
  TT && emp 
|--
  “ (query_forward_result map_l target mid) ”
  &&  emp
)

noncomputable def query_forward_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map_size : Int) (target : Int) (low : Int) (mid : Int) (high : Int) ,
forall (PreH1 : ((Znth mid map_l (0 : Int)) = target)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= mid)) (PreH6 : (mid <= high)) (PreH7 : (high < map_size)) (PreH8 : (query_forward_search_inv map_l map_size target low high)) ,
  (query_forward_result map_l target mid)

noncomputable def query_forward_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (mid : Int) (high : Int) ,
forall (PreH1 : (map_size <= 50000)) (PreH2 : (strict_increasing map_l)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= mid)) (PreH5 : (mid <= high)) (PreH6 : (high < map_size)) (PreH7 : (query_forward_search_inv map_l map_size target low high)) ,
  (intArray.full map map_size map_l)
|--
  “ (map_size <= 50000) ” &&
  “ (strict_increasing map_l) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= mid) ” &&
  “ (mid <= high) ” &&
  “ (high < map_size) ” &&
  “ (query_forward_search_inv map_l map_size target low high) ”
  &&  (((map + (mid * sizeof(INT)))) # Int |-> ((Znth mid map_l (0 : Int))))
  ** (intArray.missing_i map mid (0 : Int) map_size map_l)

noncomputable def query_forward_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (map_l : (List Int)) (map : Int) (map_size : Int) (target : Int) (low : Int) (mid : Int) (high : Int) ,
forall (PreH1 : ((Znth mid map_l (0 : Int)) ≠ target)) (PreH2 : (map_size <= 50000)) (PreH3 : (strict_increasing map_l)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= mid)) (PreH6 : (mid <= high)) (PreH7 : (high < map_size)) (PreH8 : (query_forward_search_inv map_l map_size target low high)) ,
  (intArray.full map map_size map_l)
|--
  “ ((Znth mid map_l (0 : Int)) ≠ target) ” &&
  “ (map_size <= 50000) ” &&
  “ (strict_increasing map_l) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= mid) ” &&
  “ (mid <= high) ” &&
  “ (high < map_size) ” &&
  “ (query_forward_search_inv map_l map_size target low high) ”
  &&  (((map + (mid * sizeof(INT)))) # Int |-> ((Znth mid map_l (0 : Int))))
  ** (intArray.missing_i map mid (0 : Int) map_size map_l)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_swap_return_wit_1 : swap_return_wit_1 (programVariables := programVariables)
  proof_of_swap_partial_solve_wit_1 : swap_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_swap_partial_solve_wit_2 : swap_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_swap_partial_solve_wit_3 : swap_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_swap_partial_solve_wit_4 : swap_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_partition_safety_wit_1 : partition_safety_wit_1 (programVariables := programVariables)
  proof_of_partition_safety_wit_2 : partition_safety_wit_2 (programVariables := programVariables)
  proof_of_partition_safety_wit_3 : partition_safety_wit_3 (programVariables := programVariables)
  proof_of_partition_safety_wit_4 : partition_safety_wit_4 (programVariables := programVariables)
  proof_of_partition_safety_wit_5 : partition_safety_wit_5 (programVariables := programVariables)
  proof_of_partition_safety_wit_6 : partition_safety_wit_6 (programVariables := programVariables)
  proof_of_partition_safety_wit_7 : partition_safety_wit_7 (programVariables := programVariables)
  proof_of_partition_safety_wit_8 : partition_safety_wit_8 (programVariables := programVariables)
  proof_of_partition_safety_wit_9 : partition_safety_wit_9 (programVariables := programVariables)
  proof_of_partition_safety_wit_10 : partition_safety_wit_10 (programVariables := programVariables)
  proof_of_partition_safety_wit_11 : partition_safety_wit_11 (programVariables := programVariables)
  proof_of_partition_safety_wit_12 : partition_safety_wit_12 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_1 : partition_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_2 : partition_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_3 : partition_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_4 : partition_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_1 : quicksort_range_safety_wit_1 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_2 : quicksort_range_safety_wit_2 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_3 : quicksort_range_safety_wit_3 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_4 : quicksort_range_safety_wit_4 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_5 : quicksort_range_safety_wit_5 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_6 : quicksort_range_safety_wit_6 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_7 : quicksort_range_safety_wit_7 (programVariables := programVariables)
  proof_of_quicksort_range_partial_solve_wit_1 : quicksort_range_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_quicksort_range_partial_solve_wit_2 : quicksort_range_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_quicksort_range_partial_solve_wit_3 : quicksort_range_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_quicksort_range_partial_solve_wit_4 : quicksort_range_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_int_array_quicksort_safety_wit_1 : int_array_quicksort_safety_wit_1 (programVariables := programVariables)
  proof_of_int_array_quicksort_safety_wit_2 : int_array_quicksort_safety_wit_2 (programVariables := programVariables)
  proof_of_int_array_quicksort_safety_wit_3 : int_array_quicksort_safety_wit_3 (programVariables := programVariables)
  proof_of_int_array_quicksort_partial_solve_wit_1 : int_array_quicksort_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_discretize_safety_wit_1 : discretize_safety_wit_1 (programVariables := programVariables)
  proof_of_discretize_safety_wit_2 : discretize_safety_wit_2 (programVariables := programVariables)
  proof_of_discretize_safety_wit_3 : discretize_safety_wit_3 (programVariables := programVariables)
  proof_of_discretize_safety_wit_4 : discretize_safety_wit_4 (programVariables := programVariables)
  proof_of_discretize_safety_wit_5 : discretize_safety_wit_5 (programVariables := programVariables)
  proof_of_discretize_safety_wit_6 : discretize_safety_wit_6 (programVariables := programVariables)
  proof_of_discretize_safety_wit_7 : discretize_safety_wit_7 (programVariables := programVariables)
  proof_of_discretize_safety_wit_8 : discretize_safety_wit_8 (programVariables := programVariables)
  proof_of_discretize_safety_wit_9 : discretize_safety_wit_9 (programVariables := programVariables)
  proof_of_discretize_safety_wit_10 : discretize_safety_wit_10 (programVariables := programVariables)
  proof_of_discretize_safety_wit_11 : discretize_safety_wit_11 (programVariables := programVariables)
  proof_of_discretize_safety_wit_12 : discretize_safety_wit_12 (programVariables := programVariables)
  proof_of_discretize_safety_wit_13 : discretize_safety_wit_13 (programVariables := programVariables)
  proof_of_discretize_partial_solve_wit_1 : discretize_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_discretize_partial_solve_wit_2 : discretize_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_discretize_partial_solve_wit_3 : discretize_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_discretize_partial_solve_wit_4 : discretize_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_discretize_partial_solve_wit_5 : discretize_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_discretize_partial_solve_wit_6 : discretize_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_discretize_partial_solve_wit_7 : discretize_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_query_forward_safety_wit_1 : query_forward_safety_wit_1 (programVariables := programVariables)
  proof_of_query_forward_safety_wit_3 : query_forward_safety_wit_3 (programVariables := programVariables)
  proof_of_query_forward_safety_wit_5 : query_forward_safety_wit_5 (programVariables := programVariables)
  proof_of_query_forward_safety_wit_6 : query_forward_safety_wit_6 (programVariables := programVariables)
  proof_of_query_forward_safety_wit_7 : query_forward_safety_wit_7 (programVariables := programVariables)
  proof_of_query_forward_safety_wit_8 : query_forward_safety_wit_8 (programVariables := programVariables)
  proof_of_query_forward_safety_wit_9 : query_forward_safety_wit_9 (programVariables := programVariables)
  proof_of_query_forward_safety_wit_10 : query_forward_safety_wit_10 (programVariables := programVariables)
  proof_of_query_forward_safety_wit_11 : query_forward_safety_wit_11 (programVariables := programVariables)
  proof_of_query_forward_safety_wit_12 : query_forward_safety_wit_12 (programVariables := programVariables)
  proof_of_query_forward_safety_wit_13 : query_forward_safety_wit_13 (programVariables := programVariables)
  proof_of_query_forward_partial_solve_wit_1 : query_forward_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_query_forward_partial_solve_wit_2 : query_forward_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_partition_entail_wit_1 : partition_entail_wit_1 (programVariables := programVariables)
  proof_of_partition_entail_wit_2_1 : partition_entail_wit_2_1 (programVariables := programVariables)
  proof_of_partition_entail_wit_2_2 : partition_entail_wit_2_2 (programVariables := programVariables)
  proof_of_partition_return_wit_1 : partition_return_wit_1 (programVariables := programVariables)
  proof_of_quicksort_range_return_wit_1 : quicksort_range_return_wit_1 (programVariables := programVariables)
  proof_of_quicksort_range_return_wit_2 : quicksort_range_return_wit_2 (programVariables := programVariables)
  proof_of_quicksort_range_return_wit_3 : quicksort_range_return_wit_3 (programVariables := programVariables)
  proof_of_quicksort_range_return_wit_4 : quicksort_range_return_wit_4 (programVariables := programVariables)
  proof_of_int_array_quicksort_return_wit_1 : int_array_quicksort_return_wit_1 (programVariables := programVariables)
  proof_of_discretize_entail_wit_1 : discretize_entail_wit_1 (programVariables := programVariables)
  proof_of_discretize_entail_wit_2 : discretize_entail_wit_2 (programVariables := programVariables)
  proof_of_discretize_entail_wit_3 : discretize_entail_wit_3 (programVariables := programVariables)
  proof_of_discretize_entail_wit_4 : discretize_entail_wit_4 (programVariables := programVariables)
  proof_of_discretize_entail_wit_5_1 : discretize_entail_wit_5_1 (programVariables := programVariables)
  proof_of_discretize_entail_wit_5_2 : discretize_entail_wit_5_2 (programVariables := programVariables)
  proof_of_discretize_return_wit_1 : discretize_return_wit_1 (programVariables := programVariables)
  proof_of_query_forward_safety_wit_2 : query_forward_safety_wit_2 (programVariables := programVariables)
  proof_of_query_forward_safety_wit_4 : query_forward_safety_wit_4 (programVariables := programVariables)
  proof_of_query_forward_entail_wit_1 : query_forward_entail_wit_1 (programVariables := programVariables)
  proof_of_query_forward_entail_wit_2 : query_forward_entail_wit_2 (programVariables := programVariables)
  proof_of_query_forward_entail_wit_3_1 : query_forward_entail_wit_3_1 (programVariables := programVariables)
  proof_of_query_forward_entail_wit_3_2 : query_forward_entail_wit_3_2 (programVariables := programVariables)
  proof_of_query_forward_return_wit_1 : query_forward_return_wit_1 (programVariables := programVariables)
  proof_of_query_forward_return_wit_2 : query_forward_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_goal
