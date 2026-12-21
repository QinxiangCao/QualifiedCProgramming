import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program
import SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance selection_sort_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def sortArray_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sortArray_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize a)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def sortArray_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize a)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) < (Znth i a (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH12 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (intArray.full nums numsSize ((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def sortArray_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) < (Znth i a (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH12 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (intArray.full nums numsSize ((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) >= (Znth i a (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH12 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (intArray.full nums numsSize a)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def sortArray_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) >= (Znth i a (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH12 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (intArray.full nums numsSize a)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < numsSize)) (PreH6 : ((i + 1) <= j)) (PreH7 : (j <= numsSize)) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH11 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize a)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def sortArray_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < numsSize)) (PreH6 : ((i + 1) <= j)) (PreH7 : (j <= numsSize)) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH11 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize a)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)) ,
  ((( &( "i" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l)
|--
  EX a : (List Int), EX i : Int,
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= numsSize) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int)))) ”
  &&  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize a)
) ∨
(
forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) ,
  TT && emp 
|--
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (0 : Int))) ∧ ((0 : Int) <= q)) ∧ (q < numsSize)) -> ((Znth p l (0 : Int)) <= (Znth q l (0 : Int)))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) ((0 : Int)) (l))) ” &&
  “ (Permutation l l) ”
  &&  emp
)

noncomputable def sortArray_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (0 : Int))) ∧ ((0 : Int) <= q)) ∧ (q < numsSize)) -> ((Znth p l (0 : Int)) <= (Znth q l (0 : Int))))

noncomputable def sortArray_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) ,
  (increasing ((@sublist Int) ((0 : Int)) ((0 : Int)) (l)))

noncomputable def sortArray_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) ,
  (Permutation l l)

noncomputable def sortArray_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) ,
  ((( &( "j" ) )) # Int |-> ((i + 1)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize a)
|--
  EX a_2 : (List Int), EX i_2 : Int, EX j : Int,
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < numsSize) ” &&
  “ ((i_2 + 1) <= j) ” &&
  “ (j <= numsSize) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i_2) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i_2)) ∧ (i_2 <= q)) ∧ (q < numsSize)) -> ((Znth p a_2 (0 : Int)) <= (Znth q a_2 (0 : Int)))) ” &&
  “ (selection_minimum ((@sublist Int) (i_2) (j) (a_2)) (Znth i_2 a_2 (0 : Int))) ”
  &&  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full nums numsSize a_2)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (((@Zlength Int) (a)) = numsSize)) (PreH2 : (i < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (Permutation l a)) (PreH8 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) ,
  TT && emp 
|--
  “ (selection_minimum ((@sublist Int) (i) ((i + 1)) (a)) (Znth i a (0 : Int))) ”
  &&  emp
)

noncomputable def sortArray_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (((@Zlength Int) (a)) = numsSize)) (PreH2 : (i < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (Permutation l a)) (PreH8 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) ,
  (selection_minimum ((@sublist Int) (i) ((i + 1)) (a)) (Znth i a (0 : Int)))

noncomputable def sortArray_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) < (Znth i a (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH12 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (intArray.full nums numsSize ((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
|--
  EX a_2 : (List Int), EX i_2 : Int, EX j_2 : Int,
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < numsSize) ” &&
  “ ((i_2 + 1) <= j_2) ” &&
  “ (j_2 <= numsSize) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i_2) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i_2)) ∧ (i_2 <= q)) ∧ (q < numsSize)) -> ((Znth p a_2 (0 : Int)) <= (Znth q a_2 (0 : Int)))) ” &&
  “ (selection_minimum ((@sublist Int) (i_2) (j_2) (a_2)) (Znth i_2 a_2 (0 : Int))) ”
  &&  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** (intArray.full nums numsSize a_2)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))))) = numsSize)) (PreH2 : ((Znth j a (0 : Int)) < (Znth i a (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 50000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (Permutation l a)) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH12 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH13 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  TT && emp 
|--
  “ (selection_minimum ((@sublist Int) (i) ((j + 1)) (((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))))) (Znth i ((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))) (0 : Int))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p ((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))) (0 : Int)) <= (Znth q ((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))) (0 : Int)))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a))))))) ” &&
  “ (Permutation l ((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a))))) ”
  &&  emp
)

noncomputable def sortArray_entail_wit_3_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))))) = numsSize)) (PreH2 : ((Znth j a (0 : Int)) < (Znth i a (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 50000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (Permutation l a)) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH12 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH13 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (selection_minimum ((@sublist Int) (i) ((j + 1)) (((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))))) (Znth i ((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))) (0 : Int)))

noncomputable def sortArray_entail_wit_3_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))))) = numsSize)) (PreH2 : ((Znth j a (0 : Int)) < (Znth i a (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 50000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (Permutation l a)) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH12 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH13 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p ((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))) (0 : Int)) <= (Znth q ((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))) (0 : Int))))

noncomputable def sortArray_entail_wit_3_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))))) = numsSize)) (PreH2 : ((Znth j a (0 : Int)) < (Znth i a (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 50000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (Permutation l a)) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH12 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH13 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (increasing ((@sublist Int) ((0 : Int)) (i) (((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))))))

noncomputable def sortArray_entail_wit_3_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))))) = numsSize)) (PreH2 : ((Znth j a (0 : Int)) < (Znth i a (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 50000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (Permutation l a)) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH12 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH13 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (Permutation l ((@replace_Znth Int) (j) ((Znth i a (0 : Int))) (((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))))

noncomputable def sortArray_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) >= (Znth i a (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH12 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (intArray.full nums numsSize a)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j + 1)))
|--
  EX a_2 : (List Int), EX i_2 : Int, EX j_2 : Int,
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 < numsSize) ” &&
  “ ((i_2 + 1) <= j_2) ” &&
  “ (j_2 <= numsSize) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i_2) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i_2)) ∧ (i_2 <= q)) ∧ (q < numsSize)) -> ((Znth p a_2 (0 : Int)) <= (Znth q a_2 (0 : Int)))) ” &&
  “ (selection_minimum ((@sublist Int) (i_2) (j_2) (a_2)) (Znth i_2 a_2 (0 : Int))) ”
  &&  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** (intArray.full nums numsSize a_2)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (a)) = numsSize)) (PreH2 : ((Znth j a (0 : Int)) >= (Znth i a (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 50000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (Permutation l a)) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH12 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH13 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  TT && emp 
|--
  “ (selection_minimum ((@sublist Int) (i) ((j + 1)) (a)) (Znth i a (0 : Int))) ”
  &&  emp
)

noncomputable def sortArray_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (a)) = numsSize)) (PreH2 : ((Znth j a (0 : Int)) >= (Znth i a (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 50000)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (Permutation l a)) (PreH11 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH12 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH13 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (selection_minimum ((@sublist Int) (i) ((j + 1)) (a)) (Znth i a (0 : Int)))

noncomputable def sortArray_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < numsSize)) (PreH6 : ((i + 1) <= j)) (PreH7 : (j <= numsSize)) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH11 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** (intArray.full nums numsSize a)
|--
  EX a_2 : (List Int), EX i_2 : Int,
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= i_2) ” &&
  “ (i_2 <= numsSize) ” &&
  “ (Permutation l a_2) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i_2) (a_2))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i_2)) ∧ (i_2 <= q)) ∧ (q < numsSize)) -> ((Znth p a_2 (0 : Int)) <= (Znth q a_2 (0 : Int)))) ”
  &&  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** (intArray.full nums numsSize a_2)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (a)) = numsSize)) (PreH2 : (j >= numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH12 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  TT && emp 
|--
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (i + 1))) ∧ ((i + 1) <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int)))) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) ((i + 1)) (a))) ”
  &&  emp
)

noncomputable def sortArray_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (a)) = numsSize)) (PreH2 : (j >= numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH12 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < (i + 1))) ∧ ((i + 1) <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))

noncomputable def sortArray_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (a)) = numsSize)) (PreH2 : (j >= numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH12 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (increasing ((@sublist Int) ((0 : Int)) ((i + 1)) (a)))

noncomputable def sortArray_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (Permutation l a)) (PreH7 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH8 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) ,
  (intArray.full nums numsSize a)
|--
  EX l1 : (List Int),
  “ (Permutation l l1) ” &&
  “ (increasing l1) ”
  &&  (intArray.full nums numsSize l1)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (((@Zlength Int) (a)) = numsSize)) (PreH2 : (i >= numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (Permutation l a)) (PreH8 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) ,
  TT && emp 
|--
  “ (increasing a) ”
  &&  emp
)

noncomputable def sortArray_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (a : (List Int)) (i : Int) ,
forall (PreH1 : (((@Zlength Int) (a)) = numsSize)) (PreH2 : (i >= numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (Permutation l a)) (PreH8 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH9 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) ,
  (increasing a)

noncomputable def sortArray_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < numsSize)) (PreH6 : ((i + 1) <= j)) (PreH7 : (j <= numsSize)) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH11 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (intArray.full nums numsSize a)
|--
  “ (j < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= numsSize) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int)))) ” &&
  “ (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int))) ”
  &&  (((nums + (j * sizeof(INT)))) # Int |-> ((Znth j a (0 : Int))))
  ** (intArray.missing_i nums j (0 : Int) numsSize a)

noncomputable def sortArray_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < numsSize)) (PreH6 : ((i + 1) <= j)) (PreH7 : (j <= numsSize)) (PreH8 : (Permutation l a)) (PreH9 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH10 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH11 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (intArray.full nums numsSize a)
|--
  “ (j < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= numsSize) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int)))) ” &&
  “ (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int))) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i a (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) numsSize a)

noncomputable def sortArray_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) < (Znth i a (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH12 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (intArray.full nums numsSize a)
|--
  “ ((Znth j a (0 : Int)) < (Znth i a (0 : Int))) ” &&
  “ (j < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= numsSize) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int)))) ” &&
  “ (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int))) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i a (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) numsSize a)

noncomputable def sortArray_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) < (Znth i a (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH12 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (intArray.full nums numsSize a)
|--
  “ ((Znth j a (0 : Int)) < (Znth i a (0 : Int))) ” &&
  “ (j < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= numsSize) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int)))) ” &&
  “ (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int))) ”
  &&  (((nums + (j * sizeof(INT)))) # Int |-> ((Znth j a (0 : Int))))
  ** (intArray.missing_i nums j (0 : Int) numsSize a)

noncomputable def sortArray_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) < (Znth i a (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH12 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (intArray.full nums numsSize a)
|--
  “ ((Znth j a (0 : Int)) < (Znth i a (0 : Int))) ” &&
  “ (j < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= numsSize) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int)))) ” &&
  “ (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int))) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i nums i (0 : Int) numsSize a)

noncomputable def sortArray_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (a : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j a (0 : Int)) < (Znth i a (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (Permutation l a)) (PreH10 : (increasing ((@sublist Int) ((0 : Int)) (i) (a)))) (PreH11 : forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int))))) (PreH12 : (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int)))) ,
  (intArray.full nums numsSize ((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))
|--
  “ ((Znth j a (0 : Int)) < (Znth i a (0 : Int))) ” &&
  “ (j < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= numsSize) ” &&
  “ (Permutation l a) ” &&
  “ (increasing ((@sublist Int) ((0 : Int)) (i) (a))) ” &&
  “ forall (p : Int), forall (q : Int), ((((((0 : Int) <= p) ∧ (p < i)) ∧ (i <= q)) ∧ (q < numsSize)) -> ((Znth p a (0 : Int)) <= (Znth q a (0 : Int)))) ” &&
  “ (selection_minimum ((@sublist Int) (i) (j) (a)) (Znth i a (0 : Int))) ”
  &&  (((nums + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i nums j (0 : Int) numsSize ((@replace_Znth Int) (i) ((Znth j a (0 : Int))) (a)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_sortArray_safety_wit_1 : sortArray_safety_wit_1 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_2 : sortArray_safety_wit_2 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_3 : sortArray_safety_wit_3 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_4 : sortArray_safety_wit_4 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_5 : sortArray_safety_wit_5 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_6 : sortArray_safety_wit_6 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_7 : sortArray_safety_wit_7 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_8 : sortArray_safety_wit_8 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_9 : sortArray_safety_wit_9 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_1 : sortArray_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_2 : sortArray_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_3 : sortArray_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_4 : sortArray_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_5 : sortArray_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_6 : sortArray_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_sortArray_entail_wit_1 : sortArray_entail_wit_1 (programVariables := programVariables)
  proof_of_sortArray_entail_wit_2 : sortArray_entail_wit_2 (programVariables := programVariables)
  proof_of_sortArray_entail_wit_3_1 : sortArray_entail_wit_3_1 (programVariables := programVariables)
  proof_of_sortArray_entail_wit_3_2 : sortArray_entail_wit_3_2 (programVariables := programVariables)
  proof_of_sortArray_entail_wit_4 : sortArray_entail_wit_4 (programVariables := programVariables)
  proof_of_sortArray_return_wit_1 : sortArray_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.selection_sort.selection_sort_goal
