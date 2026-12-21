import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program
import SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance choosing_inns_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def initCounts_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen : Int) (good : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 50)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "seen" ) )) # Ptr |-> (seen))
  ** ((( &( "good" ) )) # Ptr |-> (good))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.undef_full seen k)
  ** (intArray.undef_full good k)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def initCounts_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen : Int) (good : Int) (k : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = i)) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH8 : (((@Zlength Int) (good_l)) = i)) (PreH9 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) ,
  ((( &( "seen" ) )) # Ptr |-> (seen))
  ** ((( &( "good" ) )) # Ptr |-> (good))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg seen (0 : Int) i seen_l)
  ** (intArray.undef_seg seen i k)
  ** (intArray.seg good (0 : Int) i good_l)
  ** (intArray.undef_seg good i k)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def initCounts_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen : Int) (good : Int) (k : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = i)) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH8 : (((@Zlength Int) (good_l)) = i)) (PreH9 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) ,
  (intArray.seg seen (0 : Int) (i + 1) (seen_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg seen (i + 1) k)
  ** ((( &( "seen" ) )) # Ptr |-> (seen))
  ** ((( &( "good" ) )) # Ptr |-> (good))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.seg good (0 : Int) i good_l)
  ** (intArray.undef_seg good i k)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def initCounts_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen : Int) (good : Int) (k : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = i)) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH8 : (((@Zlength Int) (good_l)) = i)) (PreH9 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) ,
  (intArray.seg good (0 : Int) (i + 1) (good_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg good (i + 1) k)
  ** (intArray.seg seen (0 : Int) (i + 1) (seen_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg seen (i + 1) k)
  ** ((( &( "seen" ) )) # Ptr |-> (seen))
  ** ((( &( "good" ) )) # Ptr |-> (good))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def initCounts_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen : Int) (good : Int) (k : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = i)) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH8 : (((@Zlength Int) (good_l)) = i)) (PreH9 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) ,
  (intArray.seg good (0 : Int) (i + 1) (good_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg good (i + 1) k)
  ** (intArray.seg seen (0 : Int) (i + 1) (seen_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg seen (i + 1) k)
  ** ((( &( "seen" ) )) # Ptr |-> (seen))
  ** ((( &( "good" ) )) # Ptr |-> (good))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def initCounts_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (seen : Int) (good : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 50)) ,
  (intArray.undef_full seen k)
  ** (intArray.undef_full good k)
|--
  EX seen_l : (List Int), EX good_l : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (((@Zlength Int) (seen_l)) = (0 : Int)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l) ” &&
  “ (((@Zlength Int) (good_l)) = (0 : Int)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l) ”
  &&  (intArray.seg seen (0 : Int) (0 : Int) seen_l)
  ** (intArray.undef_seg seen (0 : Int) k)
  ** (intArray.seg good (0 : Int) (0 : Int) good_l)
  ** (intArray.undef_seg good (0 : Int) k)
) ∨
(
forall (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 50)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) (@List.nil Int)) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def initCounts_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 50)) ,
  ((@Forall Int) ((@Eq Int) ((0 : Int))) (@List.nil Int))

noncomputable def initCounts_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 50)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def initCounts_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 50)) ,
  ((@Forall Int) ((@Eq Int) ((0 : Int))) (@List.nil Int))

noncomputable def initCounts_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 50)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def initCounts_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (seen : Int) (good : Int) (k : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = i)) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH8 : (((@Zlength Int) (good_l)) = i)) (PreH9 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) ,
  (intArray.seg good (0 : Int) (i + 1) (good_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg good (i + 1) k)
  ** (intArray.seg seen (0 : Int) (i + 1) (seen_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg seen (i + 1) k)
|--
  EX seen_l_2 : (List Int), EX good_l_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= k) ” &&
  “ (((@Zlength Int) (seen_l_2)) = (i + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l_2) ” &&
  “ (((@Zlength Int) (good_l_2)) = (i + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l_2) ”
  &&  (intArray.seg seen (0 : Int) (i + 1) seen_l_2)
  ** (intArray.undef_seg seen (i + 1) k)
  ** (intArray.seg good (0 : Int) (i + 1) good_l_2)
  ** (intArray.undef_seg good (i + 1) k)
) ∨
(
forall (k : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = i)) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH8 : (((@Zlength Int) (good_l)) = i)) (PreH9 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) (good_l ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((good_l ++ ((0 : Int) :: (@List.nil Int))))) = (i + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) (seen_l ++ ((0 : Int) :: (@List.nil Int)))) ” &&
  “ (((@Zlength Int) ((seen_l ++ ((0 : Int) :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def initCounts_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = i)) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH8 : (((@Zlength Int) (good_l)) = i)) (PreH9 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) ,
  ((@Forall Int) ((@Eq Int) ((0 : Int))) (good_l ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def initCounts_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = i)) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH8 : (((@Zlength Int) (good_l)) = i)) (PreH9 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) ,
  (((@Zlength Int) ((good_l ++ ((0 : Int) :: (@List.nil Int))))) = (i + 1))

noncomputable def initCounts_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = i)) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH8 : (((@Zlength Int) (good_l)) = i)) (PreH9 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) ,
  ((@Forall Int) ((@Eq Int) ((0 : Int))) (seen_l ++ ((0 : Int) :: (@List.nil Int))))

noncomputable def initCounts_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (k : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = i)) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH8 : (((@Zlength Int) (good_l)) = i)) (PreH9 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) ,
  (((@Zlength Int) ((seen_l ++ ((0 : Int) :: (@List.nil Int))))) = (i + 1))

noncomputable def initCounts_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen : Int) (good : Int) (k : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = i)) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH8 : (((@Zlength Int) (good_l)) = i)) (PreH9 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) ,
  (intArray.seg seen (0 : Int) i seen_l)
  ** (intArray.undef_seg seen i k)
  ** (intArray.seg good (0 : Int) i good_l)
  ** (intArray.undef_seg good i k)
|--
  EX seen_l_2 : (List Int), EX good_l_2 : (List Int),
  “ (((@Zlength Int) (seen_l_2)) = k) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l_2) ” &&
  “ (((@Zlength Int) (good_l_2)) = k) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l_2) ”
  &&  (intArray.full seen k seen_l_2)
  ** (intArray.full good k good_l_2)

noncomputable def initCounts_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen : Int) (good : Int) (k : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = i)) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH8 : (((@Zlength Int) (good_l)) = i)) (PreH9 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) ,
  (intArray.seg seen (0 : Int) i seen_l)
  ** (intArray.undef_seg seen i k)
  ** (intArray.seg good (0 : Int) i good_l)
  ** (intArray.undef_seg good i k)
|--
  “ (i < k) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= k) ” &&
  “ (((@Zlength Int) (seen_l)) = i) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l) ” &&
  “ (((@Zlength Int) (good_l)) = i) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l) ”
  &&  (((seen + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg seen (i + 1) k)
  ** (intArray.seg seen (0 : Int) i seen_l)
  ** (intArray.seg good (0 : Int) i good_l)
  ** (intArray.undef_seg good i k)

noncomputable def initCounts_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen : Int) (good : Int) (k : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = i)) (PreH7 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH8 : (((@Zlength Int) (good_l)) = i)) (PreH9 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) ,
  (intArray.seg seen (0 : Int) (i + 1) (seen_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg seen (i + 1) k)
  ** (intArray.seg good (0 : Int) i good_l)
  ** (intArray.undef_seg good i k)
|--
  “ (i < k) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= k) ” &&
  “ (((@Zlength Int) (seen_l)) = i) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l) ” &&
  “ (((@Zlength Int) (good_l)) = i) ” &&
  “ ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l) ”
  &&  (((good + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg good (i + 1) k)
  ** (intArray.seg seen (0 : Int) (i + 1) (seen_l ++ ((0 : Int) :: (@List.nil Int))))
  ** (intArray.undef_seg seen (i + 1) k)
  ** (intArray.seg good (0 : Int) i good_l)

noncomputable def copyCounts_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen_l : (List Int)) (good_old : (List Int)) (seen : Int) (good : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 50)) (PreH3 : (((@Zlength Int) (seen_l)) = k)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH6 : (((@Zlength Int) (good_old)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "seen" ) )) # Ptr |-> (seen))
  ** ((( &( "good" ) )) # Ptr |-> (good))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** (intArray.full seen k seen_l)
  ** (intArray.full good k good_old)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def copyCounts_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen_l : (List Int)) (good_old : (List Int)) (seen : Int) (good : Int) (k : Int) (good_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH9 : (((@Zlength Int) (good_old)) = k)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) (PreH12 : (((@Zlength Int) (good_cur)) = k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur)) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k)) ,
  (intArray.full good k ((@replace_Znth Int) (i) ((Znth i seen_l (0 : Int))) (good_cur)))
  ** (intArray.full seen k seen_l)
  ** ((( &( "seen" ) )) # Ptr |-> (seen))
  ** ((( &( "good" ) )) # Ptr |-> (good))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def copyCounts_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen_l : (List Int)) (good_old : (List Int)) (seen : Int) (good : Int) (k : Int) (good_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH9 : (((@Zlength Int) (good_old)) = k)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) (PreH12 : (((@Zlength Int) (good_cur)) = k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur)) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k)) ,
  (intArray.full good k ((@replace_Znth Int) (i) ((Znth i seen_l (0 : Int))) (good_cur)))
  ** (intArray.full seen k seen_l)
  ** ((( &( "seen" ) )) # Ptr |-> (seen))
  ** ((( &( "good" ) )) # Ptr |-> (good))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def copyCounts_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (seen_l : (List Int)) (good_old : (List Int)) (seen : Int) (good : Int) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 50)) (PreH3 : (((@Zlength Int) (seen_l)) = k)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH6 : (((@Zlength Int) (good_old)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) ,
  (intArray.full seen k seen_l)
  ** (intArray.full good k good_old)
|--
  EX good_cur : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (((@Zlength Int) (seen_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l) ” &&
  “ (((@Zlength Int) (good_old)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old) ” &&
  “ (((@Zlength Int) (good_cur)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur) ” &&
  “ (InnsCopiedPrefix seen_l good_old good_cur (0 : Int) k) ”
  &&  (intArray.full seen k seen_l)
  ** (intArray.full good k good_cur)
) ∨
(
forall (seen_l : (List Int)) (good_old : (List Int)) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 50)) (PreH3 : (((@Zlength Int) (seen_l)) = k)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH6 : (((@Zlength Int) (good_old)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) ,
  TT && emp 
|--
  “ (InnsCopiedPrefix seen_l good_old good_old (0 : Int) k) ”
  &&  emp
)

noncomputable def copyCounts_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen_l : (List Int)) (good_old : (List Int)) (k : Int) ,
forall (PreH1 : (1 <= k)) (PreH2 : (k <= 50)) (PreH3 : (((@Zlength Int) (seen_l)) = k)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH6 : (((@Zlength Int) (good_old)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) ,
  (InnsCopiedPrefix seen_l good_old good_old (0 : Int) k)

noncomputable def copyCounts_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (seen_l : (List Int)) (good_old : (List Int)) (seen : Int) (good : Int) (k : Int) (good_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH9 : (((@Zlength Int) (good_old)) = k)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) (PreH12 : (((@Zlength Int) (good_cur)) = k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur)) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k)) ,
  (intArray.full good k ((@replace_Znth Int) (i) ((Znth i seen_l (0 : Int))) (good_cur)))
  ** (intArray.full seen k seen_l)
|--
  EX good_cur_2 : (List Int),
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= k) ” &&
  “ (((@Zlength Int) (seen_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l) ” &&
  “ (((@Zlength Int) (good_old)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old) ” &&
  “ (((@Zlength Int) (good_cur_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur_2) ” &&
  “ (InnsCopiedPrefix seen_l good_old good_cur_2 (i + 1) k) ”
  &&  (intArray.full seen k seen_l)
  ** (intArray.full good k good_cur_2)
) ∨
(
forall (seen_l : (List Int)) (good_old : (List Int)) (k : Int) (good_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH9 : (((@Zlength Int) (good_old)) = k)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) (PreH12 : (((@Zlength Int) (good_cur)) = k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur)) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k)) ,
  TT && emp 
|--
  “ (InnsCopiedPrefix seen_l good_old ((@replace_Znth Int) (i) ((Znth i seen_l (0 : Int))) (good_cur)) (i + 1) k) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) ((@replace_Znth Int) (i) ((Znth i seen_l (0 : Int))) (good_cur))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (i) ((Znth i seen_l (0 : Int))) (good_cur))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (i) ((Znth i seen_l (0 : Int))) (good_cur)))) = k) ”
  &&  emp
)

noncomputable def copyCounts_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen_l : (List Int)) (good_old : (List Int)) (k : Int) (good_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH9 : (((@Zlength Int) (good_old)) = k)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) (PreH12 : (((@Zlength Int) (good_cur)) = k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur)) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k)) ,
  (InnsCopiedPrefix seen_l good_old ((@replace_Znth Int) (i) ((Znth i seen_l (0 : Int))) (good_cur)) (i + 1) k)

noncomputable def copyCounts_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen_l : (List Int)) (good_old : (List Int)) (k : Int) (good_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH9 : (((@Zlength Int) (good_old)) = k)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) (PreH12 : (((@Zlength Int) (good_cur)) = k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur)) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k)) ,
  ((@Forall Int) ((GE.ge (α := Int)) (200000)) ((@replace_Znth Int) (i) ((Znth i seen_l (0 : Int))) (good_cur)))

noncomputable def copyCounts_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen_l : (List Int)) (good_old : (List Int)) (k : Int) (good_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH9 : (((@Zlength Int) (good_old)) = k)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) (PreH12 : (((@Zlength Int) (good_cur)) = k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur)) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (i) ((Znth i seen_l (0 : Int))) (good_cur)))

noncomputable def copyCounts_entail_wit_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen_l : (List Int)) (good_old : (List Int)) (k : Int) (good_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH9 : (((@Zlength Int) (good_old)) = k)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) (PreH12 : (((@Zlength Int) (good_cur)) = k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur)) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k)) ,
  (((@Zlength Int) (((@replace_Znth Int) (i) ((Znth i seen_l (0 : Int))) (good_cur)))) = k)

noncomputable def copyCounts_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (seen_l : (List Int)) (good_old : (List Int)) (seen : Int) (good : Int) (k : Int) (good_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH9 : (((@Zlength Int) (good_old)) = k)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) (PreH12 : (((@Zlength Int) (good_cur)) = k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur)) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k)) ,
  (intArray.full seen k seen_l)
  ** (intArray.full good k good_cur)
|--
  (intArray.full seen k seen_l)
  ** (intArray.full good k seen_l)
) ∨
(
forall (seen_l : (List Int)) (good_old : (List Int)) (k : Int) (good_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH9 : (((@Zlength Int) (good_old)) = k)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) (PreH12 : (((@Zlength Int) (good_cur)) = k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur)) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k)) ,
  TT && emp 
|--
  “ (good_cur = seen_l) ”
  &&  emp
)

noncomputable def copyCounts_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen_l : (List Int)) (good_old : (List Int)) (k : Int) (good_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i >= k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH9 : (((@Zlength Int) (good_old)) = k)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) (PreH12 : (((@Zlength Int) (good_cur)) = k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur)) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k)) ,
  (good_cur = seen_l)

noncomputable def copyCounts_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen_l : (List Int)) (good_old : (List Int)) (seen : Int) (good : Int) (k : Int) (good_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH9 : (((@Zlength Int) (good_old)) = k)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) (PreH12 : (((@Zlength Int) (good_cur)) = k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur)) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k)) ,
  (intArray.full seen k seen_l)
  ** (intArray.full good k good_cur)
|--
  “ (i < k) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= k) ” &&
  “ (((@Zlength Int) (seen_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l) ” &&
  “ (((@Zlength Int) (good_old)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old) ” &&
  “ (((@Zlength Int) (good_cur)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur) ” &&
  “ (InnsCopiedPrefix seen_l good_old good_cur i k) ”
  &&  (((seen + (i * sizeof(INT)))) # Int |-> ((Znth i seen_l (0 : Int))))
  ** (intArray.missing_i seen i (0 : Int) k seen_l)
  ** (intArray.full good k good_cur)

noncomputable def copyCounts_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (seen_l : (List Int)) (good_old : (List Int)) (seen : Int) (good : Int) (k : Int) (good_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < k)) (PreH2 : (1 <= k)) (PreH3 : (k <= 50)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= k)) (PreH6 : (((@Zlength Int) (seen_l)) = k)) (PreH7 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH8 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l)) (PreH9 : (((@Zlength Int) (good_old)) = k)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old)) (PreH12 : (((@Zlength Int) (good_cur)) = k)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur)) (PreH15 : (InnsCopiedPrefix seen_l good_old good_cur i k)) ,
  (intArray.full seen k seen_l)
  ** (intArray.full good k good_cur)
|--
  “ (i < k) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= k) ” &&
  “ (((@Zlength Int) (seen_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_l) ” &&
  “ (((@Zlength Int) (good_old)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_old) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_old) ” &&
  “ (((@Zlength Int) (good_cur)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_cur) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_cur) ” &&
  “ (InnsCopiedPrefix seen_l good_old good_cur i k) ”
  &&  (((good + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i good i (0 : Int) k good_cur)
  ** (intArray.full seen k seen_l)

noncomputable def countChoosingInns_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 50)) (PreH5 : ((0 : Int) <= p)) (PreH6 : (p <= 100)) (PreH7 : (((@Zlength Int) (colors_l)) = n)) (PreH8 : (((@Zlength Int) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) ,
  ((( &( "answer" ) )) # Int64 |->_)
  ** (intArray.undef_full ( &( "good" ) ) 50)
  ** (intArray.undef_full ( &( "seen" ) ) 50)
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def countChoosingInns_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (answer : Int) ,
forall (PreH1 : (answer = (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) ,
  ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k)
  ** (intArray.undef_full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def countChoosingInns_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (answer : Int) ,
forall (PreH1 : (answer = (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) ,
  ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k)
  ** (intArray.undef_full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def countChoosingInns_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (answer : Int) (seen_l : (List Int)) (good_l : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (seen_l)) = k)) (PreH2 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH3 : (((@Zlength Int) (good_l)) = k)) (PreH4 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) (PreH5 : (answer = (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 50)) (PreH10 : ((0 : Int) <= p)) (PreH11 : (p <= 100)) (PreH12 : (((@Zlength Int) (colors_l)) = n)) (PreH13 : (((@Zlength Int) (costs_l)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k seen_l)
  ** (intArray.full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k good_l)
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def countChoosingInns_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "seen" ) ) k seen_l)
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cost" ) )) # Int |-> (cost))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (answer + (Znth c seen_l (0 : Int)))) ”

noncomputable def countChoosingInns_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "seen" ) ) k seen_l)
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cost" ) )) # Int |-> (cost))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + (Znth c seen_l (0 : Int)))))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth c seen_l (0 : Int)) + 1)) ”

noncomputable def countChoosingInns_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "seen" ) ) k seen_l)
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cost" ) )) # Int |-> (cost))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + (Znth c seen_l (0 : Int)))))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def countChoosingInns_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_next : (List Int)) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (c = (Znth i colors_l (0 : Int)))) (PreH2 : (cost = (Znth i costs_l (0 : Int)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Int) (colors_l)) = n)) (PreH10 : (((@Zlength Int) (costs_l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH15 : ((0 : Int) <= cost)) (PreH16 : (cost <= p)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c < k)) (PreH21 : ((0 : Int) <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= ((@Zlength Int) (colors_l)))) (PreH26 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH27 : (((@Zlength Int) (seen_l)) = k)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH30 : (((@Zlength Int) (good_l)) = k)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH33 : ((0 : Int) <= (i + 1))) (PreH34 : ((i + 1) <= ((@Zlength Int) (colors_l)))) (PreH35 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH36 : (((@Zlength Int) (seen_next)) = k)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next)) (PreH39 : (((@Zlength Int) (good_l)) = k)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l)) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c seen_l (0 : Int))) seen_l good_l)) (PreH43 : (((@Zlength Int) (seen_next)) = k)) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_next)) (PreH46 : (((@Zlength Int) (good_l)) = k)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_l)) ,
  ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cost" ) )) # Int |-> (cost))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k seen_next)
  ** (intArray.full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def countChoosingInns_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_next : (List Int)) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (c = (Znth i colors_l (0 : Int)))) (PreH2 : (cost = (Znth i costs_l (0 : Int)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Int) (colors_l)) = n)) (PreH10 : (((@Zlength Int) (costs_l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH15 : ((0 : Int) <= cost)) (PreH16 : (cost <= p)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c < k)) (PreH21 : ((0 : Int) <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= ((@Zlength Int) (colors_l)))) (PreH26 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH27 : (((@Zlength Int) (seen_l)) = k)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH30 : (((@Zlength Int) (good_l)) = k)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH33 : ((0 : Int) <= (i + 1))) (PreH34 : ((i + 1) <= ((@Zlength Int) (colors_l)))) (PreH35 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH36 : (((@Zlength Int) (seen_next)) = k)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next)) (PreH39 : (((@Zlength Int) (good_l)) = k)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l)) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c seen_l (0 : Int))) seen_l good_l)) (PreH43 : (((@Zlength Int) (seen_next)) = k)) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_next)) (PreH46 : (((@Zlength Int) (good_l)) = k)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_l)) ,
  ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cost" ) )) # Int |-> (cost))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k seen_next)
  ** (intArray.full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def countChoosingInns_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "good" ) ) k good_l)
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cost" ) )) # Int |-> (cost))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((-9223372036854775808) <= (answer + (Znth c good_l (0 : Int)))) ”

noncomputable def countChoosingInns_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cost" ) )) # Int |-> (cost))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + (Znth c good_l (0 : Int)))))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth c seen_l (0 : Int)) + 1)) ”

noncomputable def countChoosingInns_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "c" ) )) # Int |-> (c))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "cost" ) )) # Int |-> (cost))
  ** ((( &( "answer" ) )) # Int64 |-> ((answer + (Znth c good_l (0 : Int)))))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def countChoosingInns_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_next : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (c = (Znth i colors_l (0 : Int)))) (PreH2 : (cost = (Znth i costs_l (0 : Int)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Int) (colors_l)) = n)) (PreH10 : (((@Zlength Int) (costs_l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= c)) (PreH18 : (c < k)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= 19999900000)) (PreH21 : ((0 : Int) <= (i + 1))) (PreH22 : ((i + 1) <= ((@Zlength Int) (colors_l)))) (PreH23 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH24 : (((@Zlength Int) (seen_next)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next)) (PreH27 : (((@Zlength Int) (seen_next)) = k)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next)) (PreH30 : (InnsPrefixCounts colors_l costs_l (i + 1) k p answer seen_next seen_next)) ,
  ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_next)
  ** (intArray.full ( &( "good" ) ) k seen_next)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def countChoosingInns_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_next : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (c = (Znth i colors_l (0 : Int)))) (PreH2 : (cost = (Znth i costs_l (0 : Int)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Int) (colors_l)) = n)) (PreH10 : (((@Zlength Int) (costs_l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= c)) (PreH18 : (c < k)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= 19999900000)) (PreH21 : ((0 : Int) <= (i + 1))) (PreH22 : ((i + 1) <= ((@Zlength Int) (colors_l)))) (PreH23 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH24 : (((@Zlength Int) (seen_next)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next)) (PreH27 : (((@Zlength Int) (seen_next)) = k)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next)) (PreH30 : (InnsPrefixCounts colors_l costs_l (i + 1) k p answer seen_next seen_next)) ,
  ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_next)
  ** (intArray.full ( &( "good" ) ) k seen_next)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def countChoosingInns_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_next : (List Int)) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (c = (Znth i colors_l (0 : Int)))) (PreH2 : (cost = (Znth i costs_l (0 : Int)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Int) (colors_l)) = n)) (PreH10 : (((@Zlength Int) (costs_l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH15 : (p < cost)) (PreH16 : (cost <= 100)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c < k)) (PreH21 : ((0 : Int) <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= ((@Zlength Int) (colors_l)))) (PreH26 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH27 : (((@Zlength Int) (seen_l)) = k)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH30 : (((@Zlength Int) (good_l)) = k)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH33 : ((0 : Int) <= (i + 1))) (PreH34 : ((i + 1) <= ((@Zlength Int) (colors_l)))) (PreH35 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH36 : (((@Zlength Int) (seen_next)) = k)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next)) (PreH39 : (((@Zlength Int) (good_l)) = k)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l)) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c good_l (0 : Int))) seen_l good_l)) (PreH43 : (InnsPrefixCounts colors_l costs_l (i + 1) k p answer seen_next good_l)) ,
  ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_next)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def countChoosingInns_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_next : (List Int)) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (c = (Znth i colors_l (0 : Int)))) (PreH2 : (cost = (Znth i costs_l (0 : Int)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Int) (colors_l)) = n)) (PreH10 : (((@Zlength Int) (costs_l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH15 : (p < cost)) (PreH16 : (cost <= 100)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c < k)) (PreH21 : ((0 : Int) <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= ((@Zlength Int) (colors_l)))) (PreH26 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH27 : (((@Zlength Int) (seen_l)) = k)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH30 : (((@Zlength Int) (good_l)) = k)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH33 : ((0 : Int) <= (i + 1))) (PreH34 : ((i + 1) <= ((@Zlength Int) (colors_l)))) (PreH35 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH36 : (((@Zlength Int) (seen_next)) = k)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next)) (PreH39 : (((@Zlength Int) (good_l)) = k)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l)) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c good_l (0 : Int))) seen_l good_l)) (PreH43 : (InnsPrefixCounts colors_l costs_l (i + 1) k p answer seen_next good_l)) ,
  ((( &( "colors" ) )) # Ptr |-> (colors))
  ** ((( &( "costs" ) )) # Ptr |-> (costs))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "p" ) )) # Int |-> (p))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "answer" ) )) # Int64 |-> (answer))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_next)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def countChoosingInns_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 50)) (PreH5 : ((0 : Int) <= p)) (PreH6 : (p <= 100)) (PreH7 : (((@Zlength Int) (colors_l)) = n)) (PreH8 : (((@Zlength Int) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) ,
  (intArray.undef_full ( &( "good" ) ) 50)
  ** (intArray.undef_full ( &( "seen" ) ) 50)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
|--
  “ ((0 : Int) = (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ”
  &&  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k)
  ** (intArray.undef_full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
) ∨
(
forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 50)) (PreH5 : ((0 : Int) <= p)) (PreH6 : (p <= 100)) (PreH7 : (((@Zlength Int) (colors_l)) = n)) (PreH8 : (((@Zlength Int) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) ,
  (intArray.undef_full ( &( "good" ) ) 50)
  ** (intArray.undef_full ( &( "seen" ) ) 50)
|--
  (intArray.undef_full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k)
  ** (intArray.undef_full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
)

noncomputable def countChoosingInns_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 50)) (PreH5 : ((0 : Int) <= p)) (PreH6 : (p <= 100)) (PreH7 : (((@Zlength Int) (colors_l)) = n)) (PreH8 : (((@Zlength Int) (costs_l)) = n)) (PreH9 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH10 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) ,
  (intArray.undef_full ( &( "good" ) ) 50)
  ** (intArray.undef_full ( &( "seen" ) ) 50)
|--
  (intArray.undef_full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k)
  ** (intArray.undef_full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)

noncomputable def countChoosingInns_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (answer : Int) (seen_l : (List Int)) (good_l : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (seen_l)) = k)) (PreH2 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH3 : (((@Zlength Int) (good_l)) = k)) (PreH4 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) (PreH5 : (answer = (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 50)) (PreH10 : ((0 : Int) <= p)) (PreH11 : (p <= 100)) (PreH12 : (((@Zlength Int) (colors_l)) = n)) (PreH13 : (((@Zlength Int) (costs_l)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) ,
  (intArray.full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k seen_l)
  ** (intArray.full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k good_l)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  EX seen_l_2 : (List Int), EX good_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((0 : Int))) seen_l_2) ” &&
  “ (((@Zlength Int) (good_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((0 : Int))) good_l_2) ” &&
  “ (InnsPrefixCounts colors_l costs_l (0 : Int) k p answer seen_l_2 good_l_2) ”
  &&  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_l_2)
  ** (intArray.full ( &( "good" ) ) k good_l_2)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
) ∨
(
forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (answer : Int) (seen_l : (List Int)) (good_l : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (seen_l)) = k)) (PreH2 : ((@Forall Int) ((@Eq Int) ((0 : Int))) seen_l)) (PreH3 : (((@Zlength Int) (good_l)) = k)) (PreH4 : ((@Forall Int) ((@Eq Int) ((0 : Int))) good_l)) (PreH5 : (answer = (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= k)) (PreH9 : (k <= 50)) (PreH10 : ((0 : Int) <= p)) (PreH11 : (p <= 100)) (PreH12 : (((@Zlength Int) (colors_l)) = n)) (PreH13 : (((@Zlength Int) (costs_l)) = n)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH17 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) ,
  (intArray.full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k seen_l)
  ** (intArray.full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k good_l)
|--
  EX seen_l_2 : (List Int), EX good_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((0 : Int))) seen_l_2) ” &&
  “ (((@Zlength Int) (good_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((0 : Int))) good_l_2) ” &&
  “ (InnsPrefixCounts colors_l costs_l (0 : Int) k p answer seen_l_2 good_l_2) ”
  &&  (intArray.full ( &( "seen" ) ) k seen_l_2)
  ** (intArray.full ( &( "good" ) ) k good_l_2)
)

noncomputable def countChoosingInns_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full costs n costs_l)
  ** (intArray.full colors n colors_l)
  ** (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  EX seen_l_2 : (List Int), EX good_l_2 : (List Int),
  “ ((Znth i colors_l (0 : Int)) = (Znth i colors_l (0 : Int))) ” &&
  “ ((Znth i costs_l (0 : Int)) = (Znth i costs_l (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= (Znth i colors_l (0 : Int))) ” &&
  “ ((Znth i colors_l (0 : Int)) < k) ” &&
  “ ((0 : Int) <= (Znth i costs_l (0 : Int))) ” &&
  “ ((Znth i costs_l (0 : Int)) <= 100) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ ((0 : Int) <= (Znth (Znth i colors_l (0 : Int)) seen_l_2 (0 : Int))) ” &&
  “ ((Znth (Znth i colors_l (0 : Int)) seen_l_2 (0 : Int)) <= i) ” &&
  “ ((0 : Int) <= (Znth (Znth i colors_l (0 : Int)) good_l_2 (0 : Int))) ” &&
  “ ((Znth (Znth i colors_l (0 : Int)) good_l_2 (0 : Int)) <= i) ” &&
  “ ((answer + (Znth (Znth i colors_l (0 : Int)) seen_l_2 (0 : Int))) <= 9223372036854775807) ” &&
  “ ((answer + (Znth (Znth i colors_l (0 : Int)) good_l_2 (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth (Znth i colors_l (0 : Int)) seen_l_2 (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l_2) ” &&
  “ (((@Zlength Int) (good_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l_2) ” &&
  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l_2 good_l_2) ”
  &&  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_l_2)
  ** (intArray.full ( &( "good" ) ) k good_l_2)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
) ∨
(
forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  TT && emp 
|--
  “ (((Znth (Znth i colors_l (0 : Int)) seen_l (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((answer + (Znth (Znth i colors_l (0 : Int)) good_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((answer + (Znth (Znth i colors_l (0 : Int)) seen_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((Znth (Znth i colors_l (0 : Int)) good_l (0 : Int)) <= i) ” &&
  “ ((0 : Int) <= (Znth (Znth i colors_l (0 : Int)) good_l (0 : Int))) ” &&
  “ ((Znth (Znth i colors_l (0 : Int)) seen_l (0 : Int)) <= i) ” &&
  “ ((0 : Int) <= (Znth (Znth i colors_l (0 : Int)) seen_l (0 : Int))) ” &&
  “ ((Znth i costs_l (0 : Int)) <= 100) ” &&
  “ ((0 : Int) <= (Znth i costs_l (0 : Int))) ” &&
  “ ((Znth i colors_l (0 : Int)) < k) ” &&
  “ ((0 : Int) <= (Znth i colors_l (0 : Int))) ”
  &&  emp
)

noncomputable def countChoosingInns_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (((Znth (Znth i colors_l (0 : Int)) seen_l (0 : Int)) + 1) <= INT_MAX)

noncomputable def countChoosingInns_entail_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  ((answer + (Znth (Znth i colors_l (0 : Int)) good_l (0 : Int))) <= 9223372036854775807)

noncomputable def countChoosingInns_entail_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  ((answer + (Znth (Znth i colors_l (0 : Int)) seen_l (0 : Int))) <= 9223372036854775807)

noncomputable def countChoosingInns_entail_wit_3_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  ((Znth (Znth i colors_l (0 : Int)) good_l (0 : Int)) <= i)

noncomputable def countChoosingInns_entail_wit_3_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  ((0 : Int) <= (Znth (Znth i colors_l (0 : Int)) good_l (0 : Int)))

noncomputable def countChoosingInns_entail_wit_3_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  ((Znth (Znth i colors_l (0 : Int)) seen_l (0 : Int)) <= i)

noncomputable def countChoosingInns_entail_wit_3_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  ((0 : Int) <= (Znth (Znth i colors_l (0 : Int)) seen_l (0 : Int)))

noncomputable def countChoosingInns_entail_wit_3_split_goal_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  ((Znth i costs_l (0 : Int)) <= 100)

noncomputable def countChoosingInns_entail_wit_3_split_goal_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  ((0 : Int) <= (Znth i costs_l (0 : Int)))

noncomputable def countChoosingInns_entail_wit_3_split_goal_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  ((Znth i colors_l (0 : Int)) < k)

noncomputable def countChoosingInns_entail_wit_3_split_goal_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  ((0 : Int) <= (Znth i colors_l (0 : Int)))

noncomputable def countChoosingInns_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "seen" ) ) k ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)))
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  EX seen_next : (List Int), EX seen_l_2 : (List Int), EX good_l_2 : (List Int),
  “ (c = (Znth i colors_l (0 : Int))) ” &&
  “ (cost = (Znth i costs_l (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= (answer + (Znth c seen_l (0 : Int)))) ” &&
  “ ((answer + (Znth c seen_l (0 : Int))) <= 19999900000) ” &&
  “ (seen_next = ((@replace_Znth Int) (c) (((Znth c seen_l_2 (0 : Int)) + 1)) (seen_l_2))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l_2) ” &&
  “ (((@Zlength Int) (good_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_next)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next) ” &&
  “ (((@Zlength Int) (good_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l_2) ” &&
  “ (InnsPrefixCounts colors_l costs_l i k p ((answer + (Znth c seen_l (0 : Int))) - (Znth c seen_l_2 (0 : Int))) seen_l_2 good_l_2) ” &&
  “ (((@Zlength Int) (seen_next)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_next) ” &&
  “ (((@Zlength Int) (good_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_l_2) ”
  &&  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k seen_next)
  ** (intArray.full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k good_l_2)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
) ∨
(
forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "seen" ) ) k ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)))
  ** (intArray.full ( &( "good" ) ) k good_l)
|--
  EX seen_l_2 : (List Int), EX good_l_2 : (List Int),
  “ (c = (Znth i colors_l (0 : Int))) ” &&
  “ (cost = (Znth i costs_l (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= (answer + (Znth c seen_l (0 : Int)))) ” &&
  “ ((answer + (Znth c seen_l (0 : Int))) <= 19999900000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l_2) ” &&
  “ (((@Zlength Int) (good_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (c) (((Znth c seen_l_2 (0 : Int)) + 1)) (seen_l_2)))) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (c) (((Znth c seen_l_2 (0 : Int)) + 1)) (seen_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) ((@replace_Znth Int) (c) (((Znth c seen_l_2 (0 : Int)) + 1)) (seen_l_2))) ” &&
  “ (((@Zlength Int) (good_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l_2) ” &&
  “ (InnsPrefixCounts colors_l costs_l i k p ((answer + (Znth c seen_l (0 : Int))) - (Znth c seen_l_2 (0 : Int))) seen_l_2 good_l_2) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (c) (((Znth c seen_l_2 (0 : Int)) + 1)) (seen_l_2)))) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (c) (((Znth c seen_l_2 (0 : Int)) + 1)) (seen_l_2))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) ((@replace_Znth Int) (c) (((Znth c seen_l_2 (0 : Int)) + 1)) (seen_l_2))) ” &&
  “ (((@Zlength Int) (good_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_l_2) ”
  &&  (intArray.full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k ((@replace_Znth Int) (c) (((Znth c seen_l_2 (0 : Int)) + 1)) (seen_l_2)))
  ** (intArray.full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k good_l_2)
)

noncomputable def countChoosingInns_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_next : (List Int)) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (c = (Znth i colors_l (0 : Int)))) (PreH2 : (cost = (Znth i costs_l (0 : Int)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Int) (colors_l)) = n)) (PreH10 : (((@Zlength Int) (costs_l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH15 : ((0 : Int) <= cost)) (PreH16 : (cost <= p)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c < k)) (PreH21 : ((0 : Int) <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= ((@Zlength Int) (colors_l)))) (PreH26 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH27 : (((@Zlength Int) (seen_l)) = k)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH30 : (((@Zlength Int) (good_l)) = k)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH33 : ((0 : Int) <= (i + 1))) (PreH34 : ((i + 1) <= ((@Zlength Int) (colors_l)))) (PreH35 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH36 : (((@Zlength Int) (seen_next)) = k)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next)) (PreH39 : (((@Zlength Int) (good_l)) = k)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l)) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c seen_l (0 : Int))) seen_l good_l)) (PreH43 : (((@Zlength Int) (seen_next)) = k)) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_next)) (PreH46 : (((@Zlength Int) (good_l)) = k)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_l)) ,
  (intArray.full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k seen_next)
  ** (intArray.full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k seen_next)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  EX seen_next_2 : (List Int),
  “ (c = (Znth i colors_l (0 : Int))) ” &&
  “ (cost = (Znth i costs_l (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_next_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next_2) ” &&
  “ (((@Zlength Int) (seen_next_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next_2) ” &&
  “ (InnsPrefixCounts colors_l costs_l (i + 1) k p answer seen_next_2 seen_next_2) ”
  &&  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_next_2)
  ** (intArray.full ( &( "good" ) ) k seen_next_2)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
) ∨
(
forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_next : (List Int)) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (c = (Znth i colors_l (0 : Int)))) (PreH2 : (cost = (Znth i costs_l (0 : Int)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Int) (colors_l)) = n)) (PreH10 : (((@Zlength Int) (costs_l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH15 : ((0 : Int) <= cost)) (PreH16 : (cost <= p)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c < k)) (PreH21 : ((0 : Int) <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= ((@Zlength Int) (colors_l)))) (PreH26 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH27 : (((@Zlength Int) (seen_l)) = k)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH30 : (((@Zlength Int) (good_l)) = k)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH33 : ((0 : Int) <= (i + 1))) (PreH34 : ((i + 1) <= ((@Zlength Int) (colors_l)))) (PreH35 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH36 : (((@Zlength Int) (seen_next)) = k)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next)) (PreH39 : (((@Zlength Int) (good_l)) = k)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l)) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c seen_l (0 : Int))) seen_l good_l)) (PreH43 : (((@Zlength Int) (seen_next)) = k)) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_next)) (PreH46 : (((@Zlength Int) (good_l)) = k)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_l)) ,
  (intArray.full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k seen_next)
  ** (intArray.full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k seen_next)
|--
  EX seen_next_2 : (List Int),
  “ (c = (Znth i colors_l (0 : Int))) ” &&
  “ (cost = (Znth i costs_l (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_next_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next_2) ” &&
  “ (((@Zlength Int) (seen_next_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next_2) ” &&
  “ (InnsPrefixCounts colors_l costs_l (i + 1) k p answer seen_next_2 seen_next_2) ”
  &&  (intArray.full ( &( "seen" ) ) k seen_next_2)
  ** (intArray.full ( &( "good" ) ) k seen_next_2)
)

noncomputable def countChoosingInns_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "seen" ) ) k ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)))
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  EX seen_next : (List Int), EX seen_l_2 : (List Int), EX good_l_2 : (List Int),
  “ (c = (Znth i colors_l (0 : Int))) ” &&
  “ (cost = (Znth i costs_l (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ (p < cost) ” &&
  “ (cost <= 100) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= (answer + (Znth c good_l (0 : Int)))) ” &&
  “ ((answer + (Znth c good_l (0 : Int))) <= 19999900000) ” &&
  “ (seen_next = ((@replace_Znth Int) (c) (((Znth c seen_l_2 (0 : Int)) + 1)) (seen_l_2))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l_2) ” &&
  “ (((@Zlength Int) (good_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l_2) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_next)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next) ” &&
  “ (((@Zlength Int) (good_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l_2) ” &&
  “ (InnsPrefixCounts colors_l costs_l i k p ((answer + (Znth c good_l (0 : Int))) - (Znth c good_l_2 (0 : Int))) seen_l_2 good_l_2) ” &&
  “ (InnsPrefixCounts colors_l costs_l (i + 1) k p (answer + (Znth c good_l (0 : Int))) seen_next good_l_2) ”
  &&  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_next)
  ** (intArray.full ( &( "good" ) ) k good_l_2)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
) ∨
(
forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  TT && emp 
|--
  “ (InnsPrefixCounts colors_l costs_l (i + 1) k p (answer + (Znth c good_l (0 : Int))) ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)) good_l) ” &&
  “ (InnsPrefixCounts colors_l costs_l i k p ((answer + (Znth c good_l (0 : Int))) - (Znth c good_l (0 : Int))) seen_l good_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l))) ” &&
  “ (((@Zlength Int) (((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)))) = k) ” &&
  “ ((answer + (Znth c good_l (0 : Int))) <= 19999900000) ”
  &&  emp
)

noncomputable def countChoosingInns_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (InnsPrefixCounts colors_l costs_l (i + 1) k p (answer + (Znth c good_l (0 : Int))) ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)) good_l)

noncomputable def countChoosingInns_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (InnsPrefixCounts colors_l costs_l i k p ((answer + (Znth c good_l (0 : Int))) - (Znth c good_l (0 : Int))) seen_l good_l)

noncomputable def countChoosingInns_entail_wit_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l)

noncomputable def countChoosingInns_entail_wit_6_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)))

noncomputable def countChoosingInns_entail_wit_6_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)))

noncomputable def countChoosingInns_entail_wit_6_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (((@Zlength Int) (((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)))) = k)

noncomputable def countChoosingInns_entail_wit_6_split_goal_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  ((answer + (Znth c good_l (0 : Int))) <= 19999900000)

noncomputable def countChoosingInns_entail_wit_7_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_next : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (c = (Znth i colors_l (0 : Int)))) (PreH2 : (cost = (Znth i costs_l (0 : Int)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Int) (colors_l)) = n)) (PreH10 : (((@Zlength Int) (costs_l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH15 : ((0 : Int) <= i)) (PreH16 : (i < n)) (PreH17 : ((0 : Int) <= c)) (PreH18 : (c < k)) (PreH19 : ((0 : Int) <= answer)) (PreH20 : (answer <= 19999900000)) (PreH21 : ((0 : Int) <= (i + 1))) (PreH22 : ((i + 1) <= ((@Zlength Int) (colors_l)))) (PreH23 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH24 : (((@Zlength Int) (seen_next)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next)) (PreH27 : (((@Zlength Int) (seen_next)) = k)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next)) (PreH30 : (InnsPrefixCounts colors_l costs_l (i + 1) k p answer seen_next seen_next)) ,
  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_next)
  ** (intArray.full ( &( "good" ) ) k seen_next)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  EX seen_l : (List Int), EX good_l : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_l) ” &&
  “ (((@Zlength Int) (good_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l) ” &&
  “ (InnsPrefixCounts colors_l costs_l (i + 1) k p answer seen_l good_l) ”
  &&  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)

noncomputable def countChoosingInns_entail_wit_7_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_next : (List Int)) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (c = (Znth i colors_l (0 : Int)))) (PreH2 : (cost = (Znth i costs_l (0 : Int)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Int) (colors_l)) = n)) (PreH10 : (((@Zlength Int) (costs_l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH15 : (p < cost)) (PreH16 : (cost <= 100)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c < k)) (PreH21 : ((0 : Int) <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= ((@Zlength Int) (colors_l)))) (PreH26 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH27 : (((@Zlength Int) (seen_l)) = k)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH30 : (((@Zlength Int) (good_l)) = k)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH33 : ((0 : Int) <= (i + 1))) (PreH34 : ((i + 1) <= ((@Zlength Int) (colors_l)))) (PreH35 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH36 : (((@Zlength Int) (seen_next)) = k)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next)) (PreH39 : (((@Zlength Int) (good_l)) = k)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l)) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c good_l (0 : Int))) seen_l good_l)) (PreH43 : (InnsPrefixCounts colors_l costs_l (i + 1) k p answer seen_next good_l)) ,
  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_next)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  EX seen_l_2 : (List Int), EX good_l_2 : (List Int),
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_l_2) ” &&
  “ (((@Zlength Int) (good_l_2)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l_2) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l_2) ” &&
  “ (InnsPrefixCounts colors_l costs_l (i + 1) k p answer seen_l_2 good_l_2) ”
  &&  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_l_2)
  ** (intArray.full ( &( "good" ) ) k good_l_2)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)

noncomputable def countChoosingInns_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (InnsPairAnswer colors_l costs_l n p answer) ”
  &&  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_full ( &( "seen" ) ) 50)
  ** (intArray.undef_full ( &( "good" ) ) 50)
) ∨
(
forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (InnsPairAnswer colors_l costs_l n p answer) ”
  &&  (intArray.undef_full ( &( "seen" ) ) 50)
  ** (intArray.undef_full ( &( "good" ) ) 50)
)

noncomputable def countChoosingInns_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (InnsPairAnswer colors_l costs_l n p answer) ”

noncomputable def countChoosingInns_entail_wit_8_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i >= n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  (intArray.undef_full ( &( "seen" ) ) 50)
  ** (intArray.undef_full ( &( "good" ) ) 50)

noncomputable def countChoosingInns_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (p : Int) (answer : Int) ,
forall (PreH1 : (InnsPairAnswer colors_l costs_l n p answer)) ,
  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
|--
  “ (InnsPairAnswer colors_l costs_l n p answer) ”
  &&  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)

noncomputable def countChoosingInns_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (answer : Int) ,
forall (PreH1 : (answer = (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) ,
  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k)
  ** (intArray.undef_full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ (answer = (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ”
  &&  (intArray.undef_full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k)
  ** (intArray.undef_full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)

noncomputable def countChoosingInns_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l) ” &&
  “ (((@Zlength Int) (good_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l) ” &&
  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l) ”
  &&  (((colors + (i * sizeof(INT)))) # Int |-> ((Znth i colors_l (0 : Int))))
  ** (intArray.missing_i colors i (0 : Int) n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)

noncomputable def countChoosingInns_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (i : Int) (answer : Int) ,
forall (PreH1 : (i < n)) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 50)) (PreH6 : ((0 : Int) <= p)) (PreH7 : (p <= 100)) (PreH8 : (((@Zlength Int) (colors_l)) = n)) (PreH9 : (((@Zlength Int) (costs_l)) = n)) (PreH10 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH11 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH14 : ((0 : Int) <= i)) (PreH15 : (i <= n)) (PreH16 : ((0 : Int) <= answer)) (PreH17 : (answer <= 19999900000)) (PreH18 : ((0 : Int) <= i)) (PreH19 : (i <= ((@Zlength Int) (colors_l)))) (PreH20 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH21 : (((@Zlength Int) (seen_l)) = k)) (PreH22 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH23 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH24 : (((@Zlength Int) (good_l)) = k)) (PreH25 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH26 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH27 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (i < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= n) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l) ” &&
  “ (((@Zlength Int) (good_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l) ” &&
  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l) ”
  &&  (((costs + (i * sizeof(INT)))) # Int |-> ((Znth i costs_l (0 : Int))))
  ** (intArray.missing_i costs i (0 : Int) n costs_l)
  ** (intArray.full colors n colors_l)
  ** (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)

noncomputable def countChoosingInns_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (cost <= p) ” &&
  “ (c = (Znth i colors_l (0 : Int))) ” &&
  “ (cost = (Znth i costs_l (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 100) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ ((0 : Int) <= (Znth c seen_l (0 : Int))) ” &&
  “ ((Znth c seen_l (0 : Int)) <= i) ” &&
  “ ((0 : Int) <= (Znth c good_l (0 : Int))) ” &&
  “ ((Znth c good_l (0 : Int)) <= i) ” &&
  “ ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l) ” &&
  “ (((@Zlength Int) (good_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l) ” &&
  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l) ”
  &&  (((( &( "seen" ) ) + (c * sizeof(INT)))) # Int |-> ((Znth c seen_l (0 : Int))))
  ** (intArray.missing_i ( &( "seen" ) ) c (0 : Int) k seen_l)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)

noncomputable def countChoosingInns_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (cost <= p) ” &&
  “ (c = (Znth i colors_l (0 : Int))) ” &&
  “ (cost = (Znth i costs_l (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 100) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ ((0 : Int) <= (Znth c seen_l (0 : Int))) ” &&
  “ ((Znth c seen_l (0 : Int)) <= i) ” &&
  “ ((0 : Int) <= (Znth c good_l (0 : Int))) ” &&
  “ ((Znth c good_l (0 : Int)) <= i) ” &&
  “ ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l) ” &&
  “ (((@Zlength Int) (good_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l) ” &&
  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l) ”
  &&  (((( &( "seen" ) ) + (c * sizeof(INT)))) # Int |-> ((Znth c seen_l (0 : Int))))
  ** (intArray.missing_i ( &( "seen" ) ) c (0 : Int) k seen_l)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)

noncomputable def countChoosingInns_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost <= p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (cost <= p) ” &&
  “ (c = (Znth i colors_l (0 : Int))) ” &&
  “ (cost = (Znth i costs_l (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 100) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ ((0 : Int) <= (Znth c seen_l (0 : Int))) ” &&
  “ ((Znth c seen_l (0 : Int)) <= i) ” &&
  “ ((0 : Int) <= (Znth c good_l (0 : Int))) ” &&
  “ ((Znth c good_l (0 : Int)) <= i) ” &&
  “ ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l) ” &&
  “ (((@Zlength Int) (good_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l) ” &&
  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l) ”
  &&  (((( &( "seen" ) ) + (c * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "seen" ) ) c (0 : Int) k seen_l)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)

noncomputable def countChoosingInns_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_next : (List Int)) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (c = (Znth i colors_l (0 : Int)))) (PreH2 : (cost = (Znth i costs_l (0 : Int)))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 50)) (PreH7 : ((0 : Int) <= p)) (PreH8 : (p <= 100)) (PreH9 : (((@Zlength Int) (colors_l)) = n)) (PreH10 : (((@Zlength Int) (costs_l)) = n)) (PreH11 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH15 : ((0 : Int) <= cost)) (PreH16 : (cost <= p)) (PreH17 : ((0 : Int) <= i)) (PreH18 : (i < n)) (PreH19 : ((0 : Int) <= c)) (PreH20 : (c < k)) (PreH21 : ((0 : Int) <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (seen_next = ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l)))) (PreH24 : ((0 : Int) <= i)) (PreH25 : (i <= ((@Zlength Int) (colors_l)))) (PreH26 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH27 : (((@Zlength Int) (seen_l)) = k)) (PreH28 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH29 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH30 : (((@Zlength Int) (good_l)) = k)) (PreH31 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH32 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH33 : ((0 : Int) <= (i + 1))) (PreH34 : ((i + 1) <= ((@Zlength Int) (colors_l)))) (PreH35 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH36 : (((@Zlength Int) (seen_next)) = k)) (PreH37 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH38 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next)) (PreH39 : (((@Zlength Int) (good_l)) = k)) (PreH40 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH41 : ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l)) (PreH42 : (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c seen_l (0 : Int))) seen_l good_l)) (PreH43 : (((@Zlength Int) (seen_next)) = k)) (PreH44 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next)) (PreH45 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_next)) (PreH46 : (((@Zlength Int) (good_l)) = k)) (PreH47 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH48 : ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_l)) ,
  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k seen_next)
  ** (intArray.full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ (((@Zlength Int) (seen_next)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_next) ” &&
  “ (((@Zlength Int) (good_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_l) ” &&
  “ (c = (Znth i colors_l (0 : Int))) ” &&
  “ (cost = (Znth i costs_l (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= p) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ (seen_next = ((@replace_Znth Int) (c) (((Znth c seen_l (0 : Int)) + 1)) (seen_l))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l) ” &&
  “ (((@Zlength Int) (good_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_next)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) seen_next) ” &&
  “ (((@Zlength Int) (good_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((i + 1))) good_l) ” &&
  “ (InnsPrefixCounts colors_l costs_l i k p (answer - (Znth c seen_l (0 : Int))) seen_l good_l) ” &&
  “ (((@Zlength Int) (seen_next)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_next) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) seen_next) ” &&
  “ (((@Zlength Int) (good_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (200000)) good_l) ”
  &&  (intArray.full (( &( "seen" ) ) + ((0 : Int) * sizeof(INT))) k seen_next)
  ** (intArray.full (( &( "good" ) ) + ((0 : Int) * sizeof(INT))) k good_l)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)

noncomputable def countChoosingInns_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (cost > p) ” &&
  “ (c = (Znth i colors_l (0 : Int))) ” &&
  “ (cost = (Znth i costs_l (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 100) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ ((0 : Int) <= (Znth c seen_l (0 : Int))) ” &&
  “ ((Znth c seen_l (0 : Int)) <= i) ” &&
  “ ((0 : Int) <= (Znth c good_l (0 : Int))) ” &&
  “ ((Znth c good_l (0 : Int)) <= i) ” &&
  “ ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l) ” &&
  “ (((@Zlength Int) (good_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l) ” &&
  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l) ”
  &&  (((( &( "good" ) ) + (c * sizeof(INT)))) # Int |-> ((Znth c good_l (0 : Int))))
  ** (intArray.missing_i ( &( "good" ) ) c (0 : Int) k good_l)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)

noncomputable def countChoosingInns_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (cost > p) ” &&
  “ (c = (Znth i colors_l (0 : Int))) ” &&
  “ (cost = (Znth i costs_l (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 100) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ ((0 : Int) <= (Znth c seen_l (0 : Int))) ” &&
  “ ((Znth c seen_l (0 : Int)) <= i) ” &&
  “ ((0 : Int) <= (Znth c good_l (0 : Int))) ” &&
  “ ((Znth c good_l (0 : Int)) <= i) ” &&
  “ ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l) ” &&
  “ (((@Zlength Int) (good_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l) ” &&
  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l) ”
  &&  (((( &( "seen" ) ) + (c * sizeof(INT)))) # Int |-> ((Znth c seen_l (0 : Int))))
  ** (intArray.missing_i ( &( "seen" ) ) c (0 : Int) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)

noncomputable def countChoosingInns_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (colors_l : (List Int)) (costs_l : (List Int)) (colors : Int) (costs : Int) (n : Int) (k : Int) (p : Int) (seen_l : (List Int)) (good_l : (List Int)) (c : Int) (i : Int) (cost : Int) (answer : Int) ,
forall (PreH1 : (cost > p)) (PreH2 : (c = (Znth i colors_l (0 : Int)))) (PreH3 : (cost = (Znth i costs_l (0 : Int)))) (PreH4 : ((0 : Int) <= n)) (PreH5 : (n <= 200000)) (PreH6 : (1 <= k)) (PreH7 : (k <= 50)) (PreH8 : ((0 : Int) <= p)) (PreH9 : (p <= 100)) (PreH10 : (((@Zlength Int) (colors_l)) = n)) (PreH11 : (((@Zlength Int) (costs_l)) = n)) (PreH12 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l)) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l)) (PreH16 : ((0 : Int) <= i)) (PreH17 : (i < n)) (PreH18 : ((0 : Int) <= c)) (PreH19 : (c < k)) (PreH20 : ((0 : Int) <= cost)) (PreH21 : (cost <= 100)) (PreH22 : ((0 : Int) <= answer)) (PreH23 : (answer <= 19999900000)) (PreH24 : ((0 : Int) <= (Znth c seen_l (0 : Int)))) (PreH25 : ((Znth c seen_l (0 : Int)) <= i)) (PreH26 : ((0 : Int) <= (Znth c good_l (0 : Int)))) (PreH27 : ((Znth c good_l (0 : Int)) <= i)) (PreH28 : ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807)) (PreH29 : ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807)) (PreH30 : (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX)) (PreH31 : ((0 : Int) <= i)) (PreH32 : (i <= ((@Zlength Int) (colors_l)))) (PreH33 : (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l)))) (PreH34 : (((@Zlength Int) (seen_l)) = k)) (PreH35 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l)) (PreH36 : ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l)) (PreH37 : (((@Zlength Int) (good_l)) = k)) (PreH38 : ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l)) (PreH39 : ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l)) (PreH40 : (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l)) ,
  (intArray.full ( &( "seen" ) ) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)
|--
  “ (cost > p) ” &&
  “ (c = (Znth i colors_l (0 : Int))) ” &&
  “ (cost = (Znth i costs_l (0 : Int))) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 200000) ” &&
  “ (1 <= k) ” &&
  “ (k <= 50) ” &&
  “ ((0 : Int) <= p) ” &&
  “ (p <= 100) ” &&
  “ (((@Zlength Int) (colors_l)) = n) ” &&
  “ (((@Zlength Int) (costs_l)) = n) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) colors_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((k - 1))) colors_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) costs_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (100)) costs_l) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= c) ” &&
  “ (c < k) ” &&
  “ ((0 : Int) <= cost) ” &&
  “ (cost <= 100) ” &&
  “ ((0 : Int) <= answer) ” &&
  “ (answer <= 19999900000) ” &&
  “ ((0 : Int) <= (Znth c seen_l (0 : Int))) ” &&
  “ ((Znth c seen_l (0 : Int)) <= i) ” &&
  “ ((0 : Int) <= (Znth c good_l (0 : Int))) ” &&
  “ ((Znth c good_l (0 : Int)) <= i) ” &&
  “ ((answer + (Znth c seen_l (0 : Int))) <= 9223372036854775807) ” &&
  “ ((answer + (Znth c good_l (0 : Int))) <= 9223372036854775807) ” &&
  “ (((Znth c seen_l (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (costs_l)) = ((@Zlength Int) (colors_l))) ” &&
  “ (((@Zlength Int) (seen_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) seen_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) seen_l) ” &&
  “ (((@Zlength Int) (good_l)) = k) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) good_l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (i)) good_l) ” &&
  “ (InnsPrefixCounts colors_l costs_l i k p answer seen_l good_l) ”
  &&  (((( &( "seen" ) ) + (c * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "seen" ) ) c (0 : Int) k seen_l)
  ** (intArray.full ( &( "good" ) ) k good_l)
  ** (intArray.full colors n colors_l)
  ** (intArray.full costs n costs_l)
  ** (intArray.undef_seg ( &( "seen" ) ) k 50)
  ** (intArray.undef_seg ( &( "good" ) ) k 50)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_initCounts_safety_wit_1 : initCounts_safety_wit_1 (programVariables := programVariables)
  proof_of_initCounts_safety_wit_2 : initCounts_safety_wit_2 (programVariables := programVariables)
  proof_of_initCounts_safety_wit_3 : initCounts_safety_wit_3 (programVariables := programVariables)
  proof_of_initCounts_safety_wit_4 : initCounts_safety_wit_4 (programVariables := programVariables)
  proof_of_initCounts_safety_wit_5 : initCounts_safety_wit_5 (programVariables := programVariables)
  proof_of_initCounts_return_wit_1 : initCounts_return_wit_1 (programVariables := programVariables)
  proof_of_initCounts_partial_solve_wit_1 : initCounts_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_initCounts_partial_solve_wit_2 : initCounts_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_copyCounts_safety_wit_1 : copyCounts_safety_wit_1 (programVariables := programVariables)
  proof_of_copyCounts_safety_wit_2 : copyCounts_safety_wit_2 (programVariables := programVariables)
  proof_of_copyCounts_safety_wit_3 : copyCounts_safety_wit_3 (programVariables := programVariables)
  proof_of_copyCounts_partial_solve_wit_1 : copyCounts_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_copyCounts_partial_solve_wit_2 : copyCounts_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_1 : countChoosingInns_safety_wit_1 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_2 : countChoosingInns_safety_wit_2 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_3 : countChoosingInns_safety_wit_3 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_4 : countChoosingInns_safety_wit_4 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_5 : countChoosingInns_safety_wit_5 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_6 : countChoosingInns_safety_wit_6 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_7 : countChoosingInns_safety_wit_7 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_8 : countChoosingInns_safety_wit_8 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_9 : countChoosingInns_safety_wit_9 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_10 : countChoosingInns_safety_wit_10 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_11 : countChoosingInns_safety_wit_11 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_12 : countChoosingInns_safety_wit_12 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_13 : countChoosingInns_safety_wit_13 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_14 : countChoosingInns_safety_wit_14 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_15 : countChoosingInns_safety_wit_15 (programVariables := programVariables)
  proof_of_countChoosingInns_safety_wit_16 : countChoosingInns_safety_wit_16 (programVariables := programVariables)
  proof_of_countChoosingInns_entail_wit_7_1 : countChoosingInns_entail_wit_7_1 (programVariables := programVariables)
  proof_of_countChoosingInns_entail_wit_7_2 : countChoosingInns_entail_wit_7_2 (programVariables := programVariables)
  proof_of_countChoosingInns_return_wit_1 : countChoosingInns_return_wit_1 (programVariables := programVariables)
  proof_of_countChoosingInns_partial_solve_wit_1 : countChoosingInns_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_countChoosingInns_partial_solve_wit_2 : countChoosingInns_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_countChoosingInns_partial_solve_wit_3 : countChoosingInns_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_countChoosingInns_partial_solve_wit_4 : countChoosingInns_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_countChoosingInns_partial_solve_wit_5 : countChoosingInns_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_countChoosingInns_partial_solve_wit_6 : countChoosingInns_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_countChoosingInns_partial_solve_wit_7 : countChoosingInns_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_countChoosingInns_partial_solve_wit_8 : countChoosingInns_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_countChoosingInns_partial_solve_wit_9 : countChoosingInns_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_countChoosingInns_partial_solve_wit_10 : countChoosingInns_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_initCounts_entail_wit_1 : initCounts_entail_wit_1 (programVariables := programVariables)
  proof_of_initCounts_entail_wit_2 : initCounts_entail_wit_2 (programVariables := programVariables)
  proof_of_copyCounts_entail_wit_1 : copyCounts_entail_wit_1 (programVariables := programVariables)
  proof_of_copyCounts_entail_wit_2 : copyCounts_entail_wit_2 (programVariables := programVariables)
  proof_of_copyCounts_return_wit_1 : copyCounts_return_wit_1 (programVariables := programVariables)
  proof_of_countChoosingInns_entail_wit_1 : countChoosingInns_entail_wit_1 (programVariables := programVariables)
  proof_of_countChoosingInns_entail_wit_2 : countChoosingInns_entail_wit_2 (programVariables := programVariables)
  proof_of_countChoosingInns_entail_wit_3 : countChoosingInns_entail_wit_3 (programVariables := programVariables)
  proof_of_countChoosingInns_entail_wit_4 : countChoosingInns_entail_wit_4 (programVariables := programVariables)
  proof_of_countChoosingInns_entail_wit_5 : countChoosingInns_entail_wit_5 (programVariables := programVariables)
  proof_of_countChoosingInns_entail_wit_6 : countChoosingInns_entail_wit_6 (programVariables := programVariables)
  proof_of_countChoosingInns_entail_wit_8 : countChoosingInns_entail_wit_8 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.choosing_inns.choosing_inns_goal
